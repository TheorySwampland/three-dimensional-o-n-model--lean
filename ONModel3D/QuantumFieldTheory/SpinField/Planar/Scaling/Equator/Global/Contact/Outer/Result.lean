module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Product
public import UniqueCFT.Entropy.WordMutual

/-! Transfer of finite mutual information through bounded resolvent tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer

open Filter Matrix MeasureTheory Set
open UniqueCFT.Entropy.Kosaki UniqueCFT.Entropy.Mutual
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
  {l : Filter ι} {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ} {C p : ℝ}

private theorem eventually_value {G : ι → ℝ → ℝ}
    (hρ : ∀ i, (ρ i).PosSemidef) (hp : 1 < p) (hC : 0 ≤ C)
    (hs : ∀ᶠ i in l, Soft (ρ i) (product (ρ i)) C p)
    (h : ∀ t : ℝ, 0 < t → ∀ K : ℝ, 0 < K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ X : Matrix (I i × J i) (I i × J i) ℝ,
        ‖X‖ ≤ K → objective (ρ i) (product (ρ i)) t X ≤ G i t + ε)
    (t : ℝ) (ht : 0 < t) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, value (ρ i) (product (ρ i)) t ≤ G i t + ε := by
  obtain ⟨K,hK,hcut⟩ := approx hp hC ht (half_pos hε)
  filter_upwards [hs,h t ht K hK (ε/2) (half_pos hε)] with i hsi hi
  apply ciSup_le
  intro X
  obtain ⟨Y,hY,hXY⟩ := hcut hsi (hρ i) (product_posSemidef (hρ i)) X
  exact hXY.trans ((add_le_add (hi Y hY) le_rfl).trans_eq
    (by rw [add_assoc,add_halves]))

private theorem eventual_envelope
    (hρ : ∀ i, (ρ i).PosSemidef) (hr : ∀ i, (ρ i).trace = 1)
    (hs : ∀ᶠ i in l, Soft (ρ i) (product (ρ i)) C p) :
    ∀ᶠ i in l, ∀ t : ℝ, 0 < t →
      integrand (value (ρ i) (product (ρ i))) t ≤ Envelope.bound C p t :=
  hs.mono fun i hi _ ht => hi.dominated (hρ i) (product_posSemidef (hρ i)) (hr i) ht

theorem eventually_lt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {Ω : H} {A B : VonNeumannAlgebra H} {y : ℝ}
    (hΩ : ‖Ω‖ = 1) (hρ : ∀ i, (ρ i).PosSemidef) (hr : ∀ i, (ρ i).trace = 1)
    (hp : 1 < p) (hC : 0 ≤ C) (hs : ∀ᶠ i in l, Soft (ρ i) (product (ρ i)) C p)
    (ht : Test l ρ (resolvent Ω A B))
    (hi : IntegrableOn (integrand (resolvent Ω A B)) (Ioi 0))
    (hy : mutualInfo Ω A B < y) : ∀ᶠ i in l, info (ρ i) < y := by
  have he := scalar (fun i => integrableOn_product (hρ i) (hr i))
    (fun i => decreasing (hρ i) (product_posSemidef (hρ i)))
    (resolvent_continuous hΩ A B) hi (Envelope.integrable C hp)
    (eventual_envelope hρ hr hs)
    (eventually_value (G := fun _ => resolvent Ω A B) hρ hp hC hs ht) hy
  exact he.mono fun i hi' => (info_eq_relativeEntropy (hρ i) (hr i)).trans_lt hi'

theorem eventually_le {I' J' : ι → Type*} [∀ i, Fintype (I' i)] [∀ i, Fintype (J' i)]
    [∀ i, DecidableEq (I' i)] [∀ i, DecidableEq (J' i)]
    {σ : ∀ i, Matrix (I' i × J' i) (I' i × J' i) ℝ} {ε : ℝ}
    (hρ : ∀ i, (ρ i).PosSemidef) (hr : ∀ i, (ρ i).trace = 1)
    (hσ : ∀ i, (σ i).PosSemidef) (hq : ∀ i, (σ i).trace = 1)
    (hp : 1 < p) (hC : 0 ≤ C) (hs : ∀ᶠ i in l, Soft (ρ i) (product (ρ i)) C p)
    (hLift : Lift l ρ σ) (hε : 0 < ε) :
    ∀ᶠ i in l, info (ρ i) ≤ info (σ i) + ε := by
  have htest (t : ℝ) (ht : 0 < t) (K : ℝ) (hK : 0 < K) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ i in l, ∀ X : Matrix (I i × J i) (I i × J i) ℝ, ‖X‖ ≤ K →
        objective (ρ i) (product (ρ i)) t X ≤ value (σ i) (product (σ i)) t + η := by
    obtain ⟨_,_,_,h⟩ := hLift t ht K hK η hη
    filter_upwards [h] with i hi X hX
    obtain ⟨f,g,_,_,hfg⟩ := hi X hX
    exact hfg.trans (add_le_add (objective_le_value (hσ i)
      (product_posSemidef (hσ i)) ht (pack f g)) le_rfl)
  have he := moving (fun i => integrableOn_product (hρ i) (hr i))
    (fun i => decreasing (hρ i) (product_posSemidef (hρ i)))
    (fun i => integrableOn_product (hσ i) (hq i))
    (fun i => decreasing (hσ i) (product_posSemidef (hσ i)))
    (fun i _ ht => sub_nonneg.mpr (value_ge (hσ i) (product_posSemidef (hσ i))
      (hq i) (trace_product (hq i)) ht))
    (Envelope.integrable C hp) (eventual_envelope hρ hr hs)
    (eventually_value hρ hp hC hs htest) hε
  filter_upwards [he] with i hi
  rw [info_eq_relativeEntropy (hρ i) (hr i),info_eq_relativeEntropy (hσ i) (hq i)]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer
end
