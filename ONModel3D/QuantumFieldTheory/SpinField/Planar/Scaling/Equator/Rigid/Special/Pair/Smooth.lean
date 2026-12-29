module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Smooth.Room


/-! A component pays one translation error before the physical
normalization. For the divergence one may instead translate the entire
central difference, moving the mirror inward by at most half its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Smooth

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete.Change
open Mesh Mesh.Grid
open Displacement (InBox rate rate_pos)
open Shell (mirror mirror_nonneg)
open scoped Topology

variable {ν : Mesh.Grid.Law} {k : ℕ} {A ρ : ℝ}

open Selection.Observation.Estimate.Discrete
open QFTInfra.LatticeMaximalCorrelation (shift shift_comm)
open Displacement (central step average average_apply)

private theorem commute (l : ℕ) (U : Raw) (j : Fin 3) :
    Displacement.divergence (Change.smooth l U) j =
      average (box l) id (Displacement.divergence U j) := by
  have he (i : Fin 3) (X : Observable) :
      central i (average (box l) id X) = average (box l) id (central i X) := by
    funext σ
    have hi (p : Site) : shift p (average (box l) id X) σ =
        ((box l).card:ℝ)⁻¹ * ∑ x ∈ box l, shift x (shift p X) σ := by
      rw [shift,Function.comp_apply,average_apply]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => ?_)
      exact congrFun (shift_comm p x X) σ
    have hs (x : Site) : shift x (central i X) σ =
        (2:ℝ)⁻¹ * (shift x (shift (step i) X) σ - shift x (shift (-step i) X) σ) := rfl
    simp only [central,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hi,average_apply,id_eq]
    rw [← mul_sub,← Finset.sum_sub_distrib, mul_left_comm,Finset.mul_sum]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun x _ => (hs x).symm)
  change (∑ i, central i (average (box l) id (fun σ => U σ i j))) = _
  simp_rw [he]
  funext σ
  simp only [Finset.sum_apply,average_apply,Displacement.divergence,shift,Function.comp_apply]
  rw [← Finset.mul_sum,Finset.sum_comm]

private theorem average_le {X : Observable} {r h s l : ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hx : InBox ν r X) (hr : r ≤ h) (hs : h+l ≤ s) :
    mirror ν (average (box l) id X) s ≤ mirror ν X h := by
  have hc : 0 < ((box l).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0,Displacement.origin_mem l⟩)
  have hf (u) (hu : u ∈ box l) : InBox ν s (shift (id u) X) :=
    (hx.move hν hu).enlarge (by omega)
  rw [Displacement.average,Shell.mirror_smul,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc]
  refine (Displacement.sum_le hν hf).trans ?_
  rw [← nsmul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun _ hu => Displacement.shift_le hν hx hr hs hu

private theorem controlled (hν : IsFreeBoundaryState betaChi ν) (W : Window) (Y : Marks)
    (hk : 4 ≤ (k:ℝ)) {ℓ M : ℝ} (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (i j : Fin 3) :
    Controlled ν (Net.reach ℓ M) (entryPrice W k 2 * ℓ⁻¹ ^ 3 * M ^ 24)
      (fun σ => Net.reading W ν Y k ℓ M σ i j) :=
  (net_translates hν W Y hk hℓ hM).original i j

theorem remove (hν : IsFreeBoundaryState betaChi ν) (W : Window) (Y : Marks)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop,
      let U := Net.reading W ν Y k
      ∀ i j, mirror ν (fun σ =>
        (Change.atWidth U A N ε - U ((N:ℝ)*ε) (depth A ε)) σ i j) ⌊ρ*N⌋₊ ≤ ε/(N:ℝ)^3 := by
  filter_upwards [layout hA hρ,bill (entryPrice_pos W hk 2).le hρ A] with ε he hb
  filter_upwards [he] with N hn
  obtain ⟨ht,hℓ,hM,hs,hr,hl,_,_,hw⟩ := hn
  intro U i j
  let X : Observable := fun σ => U ((N:ℝ)*ε) (depth A ε) σ i j
  let s := ⌊ρ*(N:ℝ)⌋₊
  let l := ⌊N*ε^8⌋₊
  have hx := controlled hν W Y hk hℓ hM i j
  have hf : mirror ν X (s/2) ≤ entryPrice W k 2 * ((N:ℝ)*ε)⁻¹ ^ 3 * depth A ε ^ 24 := by
    refine (Displacement.Odd.mirror_second hν hx.bounded _).trans ?_
    simp only [sq_abs]
    exact Real.sqrt_le_iff.mpr ⟨hx.nonneg,hx.moment ν (Or.inl rfl)⟩
  have hw' := Displacement.average_error hν hx.inBox hr hl hs
    (S := box l) (f := id) ⟨0,Displacement.origin_mem l⟩ (fun _ hu => hu)
  change mirror ν (average (box l) id X - X) s ≤ _
  rw [← neg_sub]
  simp only [mirror,Pi.neg_apply,neg_mul_neg]
  refine hw'.trans ((mul_le_mul_of_nonneg_left hf ?_).trans (hb N s ht ?_ hs hw))
  · have := rate_pos
    positivity
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) hℓ

theorem divergence (hν : IsFreeBoundaryState betaChi ν) (W : Window) (Y : Marks)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ N : ℕ in atTop,
      let U := Net.reading W ν Y k
      ∀ j, mirror ν (Displacement.divergence (Change.atWidth U A N ε) j) ⌊ρ*N⌋₊ ≤
        mirror ν (Displacement.divergence (U ((N:ℝ)*ε) (depth A ε)) j) ⌊ρ/2*N⌋₊ := by
  filter_upwards [layout hA hρ] with ε he
  filter_upwards [he] with N hn
  obtain ⟨_,hℓ,hM,_,_,_,hr,hs,_⟩ := hn
  intro U j
  rw [Change.atWidth,Change.reading,commute]
  exact average_le hν (InBox.sum fun i _ =>
    (controlled hν W Y hk hℓ hM i j).inBox.central hν i) hr hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Smooth
end
