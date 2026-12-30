module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Width
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width.Local
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width.Mirror

/-! On the lattice the report of width ε is close to a report whose width does
not depend on ε. The distance is the mirror norm at a fixed physical
distance ρ, in physical units. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid
open Selection.Observation.Estimate.Discrete
open Selection.Observation.Estimate.Discrete.Change
open Displacement
open scoped Topology

variable {ν : Grid.Law} {k : ℕ} {W : Grid.Window} {Y : Grid.Marks}
    {A C γ c H b α κ ρ : ℝ}

private theorem entry_width (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k:ℝ))
    (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ n : ℕ, 8 ≤ (n:ℝ)*t → ∀ i j,
      InBox ν ⌊ρ*n⌋₊ (fun σ => atWidth (Net.reading W ν Y k) A n t σ i j) := by
  filter_upwards [Response.Coarse.positive,Response.Coarse.small,Pair.Width.fits_wall hA hρ]
    with t ht ht' hw n hℓ i j
  let g : ℕ → ℝ := fun _ => t
  have hM : 1 ≤ depth A (g n) := depth_one hA ht ht'
  have hl : 4 ≤ length g n := by change 4 ≤ (n:ℝ)*t; linarith only [hℓ]
  have hy := sample_translates hν W Y hk hl hM (le_refl 102)
  have hr : radius g n ≤ reportRadius g 102 A n :=
    radius_le hM ht ht' (by norm_num : (1:ℝ) ≤ 102)
  refine (hy.average (radius g n) i j).inBox.enlarge ?_
  have hf : 2 * reportRadius g 102 A n + 1 ≤ ⌊ρ*n⌋₊ := hw n hℓ
  omega

private theorem price {X : Observable} {U : Raw} {J : ℝ} {n L : ℕ} (hJ : 0 < J)
    (hb : ∀ r : ℕ, 0 < r → ∀ X, Measurable X → MemLp X 2 ν.toMeasure →
      DependsOn X (box r : Set Site) → ∀ s : ℕ, 8*r < s → Shell.mirror ν X s ≤ J * prediction X r)
    (hρ : 0 < ρ) (hL : 0 < L) (hs : 8*L < ⌊ρ*n⌋₊) (hn : (n:ℝ) ≤ 32/ρ*L)
    {i j : Fin 3} (hX : X = fun σ => U σ i j) (hx : InBox ν L X) :
    (n:ℝ)^3 * Shell.mirror ν X ⌊ρ*n⌋₊ ≤ J * (32/ρ)^3 * total U L := by
  have he := hb L hL _ hx.measurable hx.memLp hx.dependsOn _ hs
  have hp := prediction_nonneg X L
  have hd : (L:ℝ)^3 * prediction X L ≤ total U L := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (bulk_le_total U L)
    rw [hX]
    exact (Finset.single_le_sum (f := fun j => prediction (fun σ => U σ i j) L)
      (fun _ _ => prediction_nonneg ..) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, prediction (fun σ => U σ i j) L)
          (fun _ _ => Finset.sum_nonneg fun _ _ => prediction_nonneg ..) (Finset.mem_univ i))
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)^3)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 3)
    (mul_nonneg hJ.le hp)).trans ?_
  rw [mul_pow]
  exact (le_of_eq (by ring : (32/ρ)^3 * (L:ℝ)^3 * (J * prediction X L) =
    J * (32/ρ)^3 * ((L:ℝ)^3 * prediction X L))).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))

private theorem box_sub {U V : Raw} {L : ℕ} {i j : Fin 3} (hu : InBox ν L fun σ => U σ i j)
    (hv : InBox ν L fun σ => V σ i j) : InBox ν L fun σ => (U - V) σ i j := hu.sub hv

private theorem split (U V R : Raw) (i j : Fin 3) :
    (fun σ => (U - R) σ i j) = (fun σ => (U - V) σ i j) + fun σ => (V - R) σ i j := by
  funext σ
  simp only [Pi.sub_apply,Matrix.sub_apply,Pi.add_apply]
  ring

theorem lattice_width (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Net.reading W ν Y k) A C γ c H b)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H b)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∀ i j,
      let U := Net.reading W ν Y k
      let X := fun σ => (reading U (reportScale α κ) A n - U ((n:ℝ)*ε) (depth A ε)) σ i j
      InBox ν ⌊ρ*n⌋₊ X ∧ (n:ℝ)^3 * Shell.mirror ν X ⌊ρ*n⌋₊ ≤ B * ε^δ + ε := by
  have hs : 0 < ρ/16 := by positivity
  obtain ⟨δ,B,hδ,hB,he⟩ := Pair.Width.compare hν hk hA hp hU hr hs (by linarith only [hu])
  obtain ⟨J,hJ,hb⟩ := Shell.mirror_bound_of_twist hν Current.bounded_twist
  refine ⟨δ,J * (32/ρ)^3 * B,hδ,by positivity,?_⟩
  have hg := tendsto_nhdsWithin_iff.mpr
    ⟨(reportScale_bound hp.alpha hp.kappa).tendsto_zero,
      (Eventually.of_forall fun n => reportScale_pos α κ n : ∀ᶠ n in atTop,
        reportScale α κ n ∈ Set.Ioi (0:ℝ))⟩
  have hin := entry_width (W := W) (Y := Y) hν hk hA hs
  filter_upwards [he,hin,Pair.Smooth.remove hν W Y hk hA hρ,Pair.Smooth.layout hA hρ,
    Response.Coarse.positive] with ε h₁ h₂ h₃ h₄ hε
  filter_upwards [h₁,Pair.Width.interior hρ,hg.eventually hin,h₃,h₄,
    (tendsto_natCast_atTop_atTop.atTop_mul_const hε).eventually_ge_atTop 8,
    hp.length.eventually_ge_atTop 8,eventually_gt_atTop 0] with n hn hl hd hs' hl' h₅ h₆ h₇
  intro i j U X
  obtain ⟨_,hℓ,hM,_,hr',_⟩ := hl'
  let F := reading U (reportScale α κ) A n
  let G := atWidth U A n ε
  let R := U ((n:ℝ)*ε) (depth A ε)
  have hF : InBox ν ⌊ρ/16*n⌋₊ (fun σ => F σ i j) := by
    unfold F
    rw [reading_width]
    exact hd n h₆ i j
  have hZ : InBox ν ⌊ρ/16*n⌋₊ (fun σ => (F - G) σ i j) := box_sub hF (h₂ n h₅ i j)
  have hle : ⌊ρ/16*n⌋₊ ≤ ⌊ρ*n⌋₊ := by have := hl.2.1; omega
  have hR : InBox ν ⌊ρ*n⌋₊ (fun σ => R σ i j) :=
    ((net_translates hν W Y hk hℓ hM).original i j).inBox.enlarge (by omega)
  have hV : InBox ν ⌊ρ*n⌋₊ (fun σ => (G - R) σ i j) := box_sub ((h₂ n h₅ i j).enlarge hle) hR
  refine ⟨box_sub (hF.enlarge hle) hR,?_⟩
  rw [show X = _ from split F G R i j]
  refine (mul_le_mul_of_nonneg_left (Displacement.add_le hν (hZ.enlarge hle) hV) (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · refine (price hJ hb hρ hl.1 hl.2.1 hl.2.2 rfl hZ).trans ?_
    rw [mul_assoc (J * (32/ρ)^3)]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  · refine (mul_le_mul_of_nonneg_left (hs' i j) (by positivity)).trans_eq ?_
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
