module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Panel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The measured expansion can be tested term by term. Its
translation differences and additive constant cancel exactly. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Finset MeasureTheory Reference Contact Signal
open Selection.Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Feedback (summed)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype I] {q : Letters A} {κ d D : ℝ} {h : ∀ S x, 0 < entries q S x}

theorem layers_add {G : ℝ} {f g : ∀ r, Word A r → ℝ} (hd : 0 < d)
    (hf : Decays q 2 d D f) (hg : Decays q 2 d G g) :
    Decays q 2 d (D+G) (f+g) ∧ summed q (f+g) = summed q f + summed q g := by
  let v (i : Bool) := if i then f else g
  let b (i : Bool) := if i then D else G
  have hv (i : Bool) (_ : i ∈ univ) : Decays q 2 d (b i) (v i) := by
    cases i
    · exact hg
    · exact hf
  constructor
  · simpa only [Fintype.sum_bool] using! Decays.sum hv (by decide)
  · simpa only [Fintype.sum_bool] using! summed_sum (k := 1) hv hd le_rfl

theorem kernel_layer (hκ : 0 < κ) (hq : Lower q κ) (hh : Homogeneous q) (hd : 0 < d)
    {n : ℕ} {L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert q} (a : ℕ → I → ℝ) {G : ℕ → ℝ}
    (hf : ∀ i < n, ∀ x, Decays q 2 d (G i) (canon h (L i (Pi.single x 1)))) :
    ∃ D, Decays q 2 d D (canon h (∑ i ∈ range n, L i (a i))) ∧
      ∀ j, Probe.read hh j (canon h (∑ i ∈ range n, L i (a i))) =
        ∑ i ∈ range n, probeRow h hh (L i) j (a i) := by
  let V (i : Fin n) := L i (a i)
  let b (i : Fin n) := ∑ x, |a i x| * G i
  have hv (i : Fin n) : Decays q 2 d (b i) (canon h (V i)) := by
    have hx (x : I) (_ : x ∈ univ) := (hf i i.isLt x).scale (a i x)
    have he : L i (a i) = ∑ x, a i x • L i (Pi.single x 1) := by
      conv_lhs => rw [pi_eq_sum_univ' (a i)]
      simp only [map_sum,map_smul]
    change Decays _ _ _ _ (coefficients h (L i (a i)))
    rw [he,map_sum]
    simp only [map_smul]
    exact Decays.sum hx (by decide)
  rw [← Fin.sum_univ_eq_sum_range (fun i => L i (a i)) n]
  refine ⟨_,finite_decays h univ (show 1 ≤ 2 by decide) (fun i _ => hv i),?_⟩
  intro j
  rw [probe_finite hκ hq hh j hd hv,← Fin.sum_univ_eq_sum_range
    (fun i => probeRow h hh (L i) j (a i)) n]
  exact sum_congr rfl fun i _ => (row_apply hκ hq hh j hd (hf i i.isLt) (a i)).symm

theorem exposed (J : Finset (Probe.Index A)) (hκ : 0 < κ) (hd : 0 < d) :
    ∃ C > (0:ℝ), ∀ {q : Letters A} (h : ∀ S x, 0 < entries q S x)
      (_ : Lower q κ) (hh : Homogeneous q)
      {n : ℕ} {L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert q} (a : ℕ → I → ℝ)
      {G τ : ℕ → ℝ} {W : ℕ → Hilbert q}
      {w : ℕ → ∀ r, Word A r → ℝ} {V : ∀ r, Word A r → ℝ} {B D : ℝ},
      Decays q 2 d D V →
      (∀ i < n, ∀ x, Decays q 2 d (G i) (canon h (L i (Pi.single x 1)))) →
      (∀ i ≤ n, Decays q 2 d (τ i) (w i)) → (∀ i ≤ n, summed q (w i) = W i) →
      Couple.Shifts hh 2 d B
        (summed q V - (∑ i ∈ range n, L i (a i) + ∑ i ∈ range (n+1), W i)) →
      ‖∑ i ∈ range n, panelAt J h hh (L i) (a i)‖ ≤ C*(D+∑ i ∈ range (n+1), τ i) := by
  obtain ⟨C,hC,hb⟩ := probe_price J hκ hd
  refine ⟨C,hC,?_⟩
  intro q h hq hh n L a G τ W w V B D hV hL hw hW hs
  obtain ⟨D₀,h₀,he⟩ := kernel_layer hκ hq hh hd a hL
  have hw' (i : ℕ) (hi : i ∈ range (n+1)) := hw i (Nat.le_of_lt_succ (mem_range.mp hi))
  have h₁ := Decays.sum hw' (show 1 ≤ 2 by decide)
  obtain ⟨h₂,h₃⟩ := layers_add hd h₀ h₁
  rw [summed_canon h (k := 1) le_rfl hd h₀,summed_sum (k := 1) hw' hd le_rfl,
    sum_congr rfl (fun i hi => hW i (Nat.le_of_lt_succ (mem_range.mp hi)))] at h₃
  rw [← h₃] at hs
  have hD := hV.nonneg
  have hT := h₁.nonneg
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le (add_nonneg hD hT))).mpr fun j => ?_
  let R := max (max D (D₀+∑ i ∈ range (n+1), τ i)) B
  have hz := Probe.shifts hκ hq hh j.val hd
    (hV.mono le_rfl le_rfl (show D ≤ R from (le_max_left _ _).trans (le_max_left _ _)))
    (h₂.mono le_rfl le_rfl ((le_max_right _ _).trans (le_max_left _ _)))
    (hs.mono le_rfl le_rfl (le_max_right _ _))
  rw [Probe.add hκ hq hh j.val hd h₀ h₁,he] at hz
  rw [Finset.sum_apply]
  change ‖∑ i ∈ range n, probeRow h hh (L i) j.val (a i)‖ ≤ _
  rw [eq_sub_of_add_eq hz.symm,mul_add]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact hb hq hh j hV
  exact hb hq hh j h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
end
