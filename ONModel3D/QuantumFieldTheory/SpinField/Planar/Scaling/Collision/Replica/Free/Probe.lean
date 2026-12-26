module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Assign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Triple

/-! Open probes of a finitely supported dose. The diagonal cutoff and
the list of all separated triples refer to the original site indices,
independently of the volume used for exhaustion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

def insert (ν : State) (v : Dose) (p n : Legs) (F : Sample Site → ℝ) : ℝ :=
  mean ν fun s => word (spin s) p n * tilt v s * F s

def probe (w : Dose) (s : Sample Site) : ℝ :=
  ∑ i ∈ w.support, w i * Probe.single i s

def near (w : Dose) (A : Finset (Site × Site)) : Finset (Site × Site) :=
  (w.support ×ˢ w.support) ∩ A

open scoped Classical in
def far (w : Dose) (A : Finset (Site × Site)) : Finset (Site × Site × Site) :=
  (w.support ×ˢ w.support ×ˢ w.support).filter (Response.apart A)

def triple (i j k : Site) (s : Sample Site) :=
  Probe.single i s * Probe.single j s * Probe.single k s

def cost (G : Site → Site → ℝ) (w : Dose) (A : Finset (Site × Site)) (K t : ℝ)
    (s : Sample Site) : ℝ :=
  t * (3 * (∑ ij ∈ near w A, w ij.1 * w ij.2 *
      Response.physicalPair (G ij.1 ij.2) ij.1 ij.2 s) +
    K⁻¹ * (∑ a ∈ far w A, w a.1 * w a.2.1 * w a.2.2 * triple a.1 a.2.1 a.2.2 s))

structure Frame (ν : State) (v : Dose) (a b : Site → ℝ) (r : ℝ) (S : Site → Site → Prop)
    (P N : Legs) (A : Set Site) : Prop where
  hv : 0 ≤ v
  scale : Scale ν v a b
  sep : Separated ν v a b S
  allowed : Chain.Allowed v S P N
  hr : 0 < r
  ha : ∀ i ∈ A, a i ≤ r
  hb : ∀ i ∈ A, b i ≤ r
  leg : ∀ i ∈ A, ∀ j, v j ≠ 0 → S j i
  source : ∀ x ∈ P, ∀ i ∈ A, S x.2 i
  target : ∀ i ∈ A, ∀ y ∈ N, S i y.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
end
