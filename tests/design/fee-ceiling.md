# Percentage fee rounded up

percentage-fee::quote must return (net, charge) totaling amount with charge = ceiling(amount * rate / 10000) for rate <= 10000.
