def enter_context(test, context):
    value = context.__enter__()
    test.addCleanup(context.__exit__, None, None, None)
    return value
