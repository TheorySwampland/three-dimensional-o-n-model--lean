module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Control
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Triangle
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Swap

/-! Transfer each independent pair of weights to a uniform pair on
its own core. Translating both cores by the same vector then identifies
the remaining sum with the two-box sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical NonGaussian Scaling Scaling.Collision Split QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ c C K : ℝ}

private theorem flat (hν : IsFreeBoundaryState betaChi ν) (i k : ℕ) (o r : Site) :
    reading ν (core i o) (core k r) (fun _ _ => 1) (fun _ _ => 1) =
      Box.sample ν i k (r-o) := by
  have hinj (p : Site) (A : Finset Site) : Set.InjOn (fun x => x+p) (A : Set Site) :=
    fun _ _ _ _ h => add_right_cancel h
  simp only [reading, one_mul, core, Finset.sum_image (hinj r _), Finset.sum_image (hinj o _),
    Box.sample, Box.window]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
  simpa only [add_assoc, sub_add_cancel] using
    Residence.fourPoint_translate (β := betaChi) (x+(r-o)) (t+(r-o)) u v o

private theorem first {i b : ℕ} {o : Site} {Q : Finset Site} {F G : Weights}
    (hc : 0 < c) (hK : 0 < K) (hf : Packet i b o c C F)
    (hg : ∀ l x, 0 ≤ G l x)
    (h : ∀ x ∈ Q, ∀ t ∈ Q, Control (patch i b o) (U ν x t) K) :
    gain c K / (Box.vol i)^2 * reading ν (core i o) Q (fun _ _ => 1) G ≤
      reading ν (patch i b o) Q F G := by
  rw [reading_eq, reading_eq, mix, Finset.mul_sum, mix]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hg 0 x) (hg 1 t))
  simpa only [mix, one_mul, Uniform] using mix_lower hc hK hf (h x hx t ht)

theorem lower (h : Magnetic ν S z μ Δ) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ {i k b j : ℕ} {o r : Site} {C : ℝ} {F G : Weights},
      Packet i b o c C F → Packet k b r c C G → Cross j (patch i b o) (patch k b r) →
      d / ((Box.vol i)^2 * (Box.vol k)^2) * Box.sample ν i k (r-o) ≤
        reading ν (patch i b o) (patch k b r) F G := by
  obtain ⟨K,hK,ht⟩ := control h
  refine ⟨(gain c K)^2,pow_pos (gain_pos hc hK) _,?_⟩
  intro i k b j o r C F G hf hg hp
  have hq : Cross j (patch k b r) (core i o) :=
    fun u hu x hx => (hp x hx u (hf.inside hu)).symm
  refine le_trans ?_ (first hc hK hf hg.nonneg (ht hp))
  rw [← flat h.free, sq (gain c K), ← div_mul_div_comm, mul_assoc, swap ν (core i o),
    swap ν (core i o)]
  exact mul_le_mul_of_nonneg_left
    (first hc hK hg (fun _ _ => zero_le_one) (ht hq))
    (div_nonneg (gain_pos hc hK).le (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
