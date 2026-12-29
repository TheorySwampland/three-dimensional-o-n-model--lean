module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Axial.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Neighbour.Two
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Axial.Truncation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Neighbour.Two
import Mathlib.Tactic.Linarith

/-! Replace an exterior row reading by fixed readings with disjoint supports. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Filter MeasureTheory UniqueCFT.Entropy Light
open Light.Plane (Whole step rowOn)
open Light.Frequency (displacedSample displaced)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {W : Ultrafilter (ℕ × ℕ)} {i : ℕ} {B C : Finset Sweep.Site}
    {X Y : Light.Ultra.operators Light.Wave.Layer} {K : ℝ}
    {S : ℕ → Whole ν →L[ℂ] Whole ν}

private theorem sample_depth {M : ℕ} {ε : ℝ} (hε : 0 < ε)
    {f : ℕ → ℤ → ℂ} {g : ℤ → ℂ} (hf : ∀ j, Tendsto (fun d => f d j) atTop (𝓝 (g j))) :
    ∃ d : ℕ, ∀ j : ℤ, j.natAbs ≤ M → ‖f d j-g j‖ ≤ ε := by
  let J := Finset.Icc (-(M:ℤ)) (M:ℤ)
  have hsmall (j : ℤ) (_ : j ∈ J) : ∀ᶠ d in atTop, ‖f d j-g j‖ ≤ ε :=
    (Metric.tendsto_nhds.mp (hf j) ε hε).mono
      (fun _ h => by simpa only [dist_eq_norm] using h.le)
  obtain ⟨d,hd⟩ := ((eventually_all_finset J).mpr hsmall).exists
  refine ⟨d,fun j hj => hd j ?_⟩
  have hj' : |j| ≤ (M:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hj
  exact Finset.mem_Icc.mpr (abs_le.mp hj')

theorem truncate (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K)
    (hE : ∀ d, ∃ E : Finset Sweep.Site, Disjoint E C ∧ Edge.Fixed hν E K (S d))
    (hS : ∀ x y : Whole ν, Tendsto (fun d => inner ℂ x (S d y)) atTop
      (𝓝 (inner ℂ x (Edge.rowWeak ν W i Y y))))
    (x y : Whole ν) (M N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : Whole ν →L[ℂ] Whole ν, Edge.Fixed hν B K P ∧
      (∃ E : Finset Sweep.Site, Disjoint E C ∧ Edge.Fixed hν E K Q) ∧
      ∀ j : ℤ, j.natAbs ≤ M →
        ‖displacedSample (step hν) P Q x y N j -
          displacedSample (step hν) (Edge.rowWeak ν W i X) (Edge.rowWeak ν W i Y) x y N j‖ ≤ ε := by
  obtain ⟨T, hT, ht⟩ := Edge.truncations hν hW hX hK
  have hTlim := Edge.truncated_weak hν hW hK ht (fun d => Edge.Fixed.bound hν (hT d))
  obtain ⟨p,hp⟩ := sample_depth (M := M) (half_pos hε) fun j =>
    Crossing.sample_weak_first hTlim (step hν) (Edge.rowWeak ν W i Y) x y N j
  obtain ⟨q,hq⟩ := sample_depth (M := M) (half_pos hε) fun j =>
    Crossing.sample_weak_second hS (step hν) (T p) x y N j
  refine ⟨T p,S q,hT p,hE q,fun j hj => ?_⟩
  calc
    _ ≤ ‖displacedSample (step hν) (T p) (S q) x y N j -
          displacedSample (step hν) (T p) (Edge.rowWeak ν W i Y) x y N j‖ +
        ‖displacedSample (step hν) (T p) (Edge.rowWeak ν W i Y) x y N j -
          displacedSample (step hν) (Edge.rowWeak ν W i X) (Edge.rowWeak ν W i Y) x y N j‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε := by linarith only [hq j hj,hp j hj]

theorem displaced_bound (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (hK : ∀ p, ‖X.val p‖ ≤ K)
    (hE : ∀ d, ∃ E : Finset Sweep.Site, Disjoint E C ∧ Edge.Fixed hν E K (S d))
    (hS : ∀ x y : Whole ν, Tendsto (fun d => inner ℂ x (S d y)) atTop
      (𝓝 (inner ℂ x (Edge.rowWeak ν W i Y y))))
    {odd : Bool} {m L : ℕ} {R : ℝ}
    (h : ∀ P Q : Whole ν →L[ℂ] Whole ν, Edge.Fixed hν B K P →
      (∃ E : Finset Sweep.Site, Disjoint E C ∧ Edge.Fixed hν E K Q) →
      ‖displaced (step hν) P Q odd m L‖ ≤ R) :
    ‖displaced (step hν) (Edge.rowWeak ν W i X) (Edge.rowWeak ν W i Y) odd m L‖ ≤ R := by
  let D := displaced (step hν) (Edge.rowWeak ν W i X) (Edge.rowWeak ν W i Y) odd m L
  let D' (d : ℕ) := displaced (step hν) (Edge.rowWeak ν W i X) (S d) odd m L
  have hD (d : ℕ) : ‖D' d‖ ≤ R :=
    Edge.displaced_rowWeak_bound hν hW hX hK (S d) odd m L (fun P hP => h P (S d) hP (hE d))
  have hR : 0 ≤ R := (norm_nonneg (D' 0)).trans (hD 0)
  have hlim (x y : Whole ν) :
      Tendsto (fun d => ⟪x, D' d y⟫_ℂ) atTop (𝓝 ⟪x, D y⟫_ℂ) :=
    Edge.displaced_inner_right (step hν) (Edge.rowWeak ν W i X) odd m L hS x y
  change ‖D‖ ≤ R
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hR fun x y hx hy => ?_
  refine (RCLike.re_le_norm _).trans ?_
  rw [norm_inner_symm]
  apply le_of_tendsto (hlim y x).norm
  refine .of_forall fun d => ?_
  calc
    _ ≤ ‖y‖ * ‖D' d x‖ := norm_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖D' d‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left ((D' d).le_opNorm x) (norm_nonneg _)
    _ = ‖D' d‖ := by rw [hx,hy,mul_one,one_mul]
    _ ≤ R := hD d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
