module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Extrapolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Dyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The terminal aperture permits the insertion radius to grow
before applying the second-moment bound. Summing the dyadic
increments gives a power improvement close to the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical Stress
open QFTInfra.Foundation (Point radius)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Stress.Insertion.Radial (Lowest Eigen)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Recovery.Strong.Magnetic (info_mono)
open Stress.Geometry (radius_smul)
open Current.Lattice.Unique (radius_triangle)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ) (h : Joint Q)
    (ho : Critical.Interaction.OrthogonalLaw (normalizedLaw Q))
    {z : space Q Δ} {x e : Point 2} {r t : Spacing} {δ κ C : ℝ}

local notation "G" => magneticExtension (normalizedKernel Q)

/-- A smaller sphere inside the original sphere admits the same
exterior observations. -/
theorem exterior_offset {B : Radial.Ambient Q} {x y : Point 2} {r R : Spacing}
    (hB : B ∈ Radial.exterior s x R) (hy : r.val + radius (y-x) ≤ R.val) :
    B ∈ Radial.exterior s y r := by
  apply (remote_mem s y r _).mpr
  refine ((remote_mem s x R _).mp hB).mono (info_mono fun u hu => ?_)
  have ht := radius_triangle u x y
  have hv : R.val < radius (u-x) := hu
  rw [← neg_sub u y,Geometry.radius_neg] at ht
  change r.val < radius (u-y)
  linarith only [hv,hy,ht]

private theorem terminal_pair (hz : Eigen G Δ 3 z) (he : radius e = 1)
    (ht : t.val ≤ r.val/64) {B : Radial.Ambient Q}
    (hB : B ∈ Radial.exterior s x (quarterAperture r)) :
    |⟪insertion s h z (t.val • e+x) (halfHeight t),B⟫| ≤
      512*(r.val^3)⁻¹*‖z‖*‖B‖ := by
  let y := t.val • e+x
  let R : Spacing := ⟨r.val/8,div_pos r.property (by norm_num)⟩
  have hy : radius (y-x) = t.val := by
    rw [show y-x = t.val • e from add_sub_cancel_right ..,radius_smul t.property.le,he,mul_one]
  have hR : R.val + radius (y-x) ≤ (quarterAperture r).val := by
    rw [hy]
    change r.val/8+t.val ≤ r.val/4
    have hr : 0 < r.val := r.property
    linarith only [ht,hr]
  have hr' : (halfHeight t).val + radius (y-x) ≤ (quarterAperture r).val := by
    rw [hy]
    change t.val/2+t.val ≤ r.val/4
    have hr : 0 < r.val := r.property
    linarith only [ht,hr]
  rw [insertion_change s h hz (exterior_offset s hB hr') (exterior_offset s hB hR)]
  refine (abs_real_inner_le_norm ..).trans_eq ?_
  rw [insertion_norm]
  change ((r.val/8)^3)⁻¹ * ‖z‖ * ‖B‖ = _
  rw [div_pow,inv_div,div_eq_mul_inv]
  norm_num

def nearPlaneConstant (b : Spacing) (κ δ C N : ℝ) : ℝ :=
  1536*((b.val/2)^3)⁻¹*N +
    ((3072*N + 1024*(C*(1+(2:ℝ)^(2+2*κ)))*(δ^3)⁻¹) *
      (4/δ)^(-1+κ) * (1-(2:ℝ)^(-1+κ))⁻¹ + C*(4/δ)^(2+2*κ))

theorem near_plane_bound_of_forecast (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    (he : radius e = 1) {b : Spacing} (hb : b.val ≤ 1)
    (hκ : 0 < κ) (hκ' : κ < 1/2) (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hδκ : 8*δ ≤ (16:ℝ)^(-(2+κ)/κ)) (hC : 0 ≤ C)
    (D : Spacing → ℝ) (B : Spacing → Radial.Ambient Q)
    (hB : ∀ r : Spacing, r.val ≤ b.val → B r ∈ Radial.exterior s x (quarterAperture r))
    (hBnorm : ∀ r : Spacing, r.val ≤ b.val → ‖B r‖ ≤ 3)
    (herr : ∀ r : Spacing, r.val ≤ b.val → ∀ u : Spacing,
      |D u-⟪insertion s h z (u.val • e+x) (halfHeight u),B r⟫| ≤
        C*(u.val^3)⁻¹*r.val^(2+2*κ)) :
    0 ≤ nearPlaneConstant b κ δ C ‖z‖ ∧
      ∀ t : Spacing, t.val ≤ δ*b.val/4 →
        |D t| ≤ nearPlaneConstant b κ δ C ‖z‖*t.val^(-1+κ) := by
  let A := C*(1+(2:ℝ)^(2+2*κ))
  let L := 3072*‖z‖ + 1024*A*(δ^3)⁻¹
  let M := 1536*((b.val/2)^3)⁻¹*‖z‖
  let γ := -1+κ
  let k := 4/δ
  have hk : 0 < k := div_pos (by norm_num) hδ
  have hγ : γ < 0 := by dsimp only [γ]; linarith only [hκ']
  have hL : 0 ≤ L := by dsimp only [L,A]; positivity
  have hb0 : 0 < b.val := b.property
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hgeom : 0 ≤ (1-(2:ℝ)^γ)⁻¹ := by
    refine inv_nonneg.mpr (sub_nonneg.mpr ?_)
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ.le
  have hconst : nearPlaneConstant b κ δ C ‖z‖ =
      M + (L * k^γ * (1-(2:ℝ)^γ)⁻¹ + C*k^(2+2*κ)) := rfl
  rw [hconst]
  refine ⟨by positivity,?_⟩
  intro t ht
  let r₀ : Spacing := ⟨k*t.val,mul_pos hk t.property⟩
  have ht' : t.val = δ*r₀.val/4 := by
    change t.val = δ*((4/δ)*t.val)/4
    field_simp [hδ.ne']
  have hδr : r₀.val ≤ b.val := by
    apply (mul_le_mul_iff_right₀ hδ).mp
    linarith only [mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4),ht']
  have ht₁ : t.val ≤ 1 := by
    rw [ht']
    have hr0 := hδr.trans hb
    have hh := mul_le_mul_of_nonneg_left hr0 hδ.le
    linarith only [hh,hδ']
  let F (r : Spacing) := ⟪insertion s h z (t.val • e+x) (halfHeight t),B r⟫
  have hstep (r : Spacing) (hr₀ : r₀.val ≤ r.val) (hr : 2*r.val ≤ b.val) :
      |F (double r)-F r| ≤ L*r.val^γ := by
    have hr₁ : r.val ≤ b.val := by
      have h : 0 < r.val := r.property
      linarith only [hr,h]
    have hmono : B (double r) ∈ Radial.exterior s x (quarterAperture r) := by
      apply exterior_offset s (hB (double r) hr)
      change r.val/4 + radius (x-x) ≤ (2*r.val)/4
      simp only [sub_self,show radius (0:Point 2) = 0 by simp [QFTInfra.Foundation.radius],add_zero]
      have hp : 0 < r.val := r.property
      linarith
    let X : Radial.exterior s x (quarterAperture r) :=
      ⟨B (double r)-B r,Submodule.sub_mem _ hmono (hB r hr₁)⟩
    have hX : ‖X.val‖ ≤ 6 :=
      (norm_sub_le _ _).trans (by have h₁ := hBnorm (double r) hr; have h₂ := hBnorm r hr₁; linarith)
    have htR : t.val ≤ δ*(quarterAperture r).val := by
      rw [ht']
      change δ*r₀.val/4 ≤ δ*(r.val/4)
      rw [← mul_div_assoc δ r.val 4]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr₀ hδ.le) (by norm_num : (0:ℝ) ≤ 4)
    have hcost (u : Spacing) :
        |⟪insertion s h z (u.val • e+x) (halfHeight u),X.val⟫| ≤
          A*(u.val^3)⁻¹*r.val^(2+2*κ) := by
      change |⟪insertion s h z (u.val • e+x) (halfHeight u), B (double r)-B r⟫| ≤ _
      rw [inner_sub_right]
      refine (abs_sub_le _ (D u) _).trans ?_
      rw [abs_sub_comm _ (D u)]
      refine (add_le_add (herr (double r) hr u) (herr r hr₁ u)).trans_eq ?_
      change C*(u.val^3)⁻¹*(2*r.val)^(2+2*κ) + C*(u.val^3)⁻¹*r.val^(2+2*κ) = _
      rw [Real.mul_rpow (by norm_num) r.property.le]
      dsimp only [A]
      ring
    have hh := extrapolate_increment s h ho hz hl he (hr₁.trans hb) hκ hδ hδ' hδκ htR
      (by dsimp only [A]; positivity) X (fun u _ => hcost u)
    change |⟪insertion s h z (t.val • e+x) (halfHeight t), B (double r)-B r⟫| ≤ _ at hh
    rw [inner_sub_right] at hh
    have hX' : 512*‖z‖*‖X.val‖ ≤ 3072*‖z‖ :=
      (mul_le_mul_of_nonneg_left hX (show 0 ≤ 512*‖z‖ by positivity)).trans_eq (by ring)
    exact hh.trans (mul_le_mul_of_nonneg_right (add_le_add hX' le_rfl) (Real.rpow_nonneg r.property.le _))
  have hcap (r : Spacing) (hr₀ : r₀.val ≤ r.val) (hr₁ : b.val/2 ≤ r.val) (hr₂ : r.val ≤ b.val) :
      |F r| ≤ M := by
    have htR : t.val ≤ r.val/64 := by
      rw [ht']
      have hp : 0 ≤ r.val := r.property.le
      nlinarith only [mul_le_mul_of_nonneg_left hr₀ hδ.le,mul_le_mul_of_nonneg_right hδ' hp]
    have hh := terminal_pair s h (mem_eigen.mp hz.1) he htR (hB r hr₂)
    have hpow : (r.val^3)⁻¹ ≤ ((b.val/2)^3)⁻¹ :=
      inv_anti₀ (pow_pos (half_pos b.property) 3)
        (pow_le_pow_left₀ (half_pos b.property).le hr₁ 3)
    exact hh.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (norm_nonneg _))
      (hBnorm r hr₂) (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [M]; ring))
  have hs := dyadic_telescoping F hδr hγ hL hstep hcap
  have hscale (α : ℝ) : r₀.val^α = k^α*t.val^α :=
    Real.mul_rpow hk.le t.property.le
  have hinit : C*(t.val^3)⁻¹*r₀.val^(2+2*κ) ≤ (C*k^(2+2*κ))*t.val^γ := by
    rw [hscale,← show t.val^(-3:ℝ) = (t.val^3)⁻¹ by
      rw [Real.rpow_neg t.property.le,← Real.rpow_natCast]; norm_num]
    have heq : t.val^(-3:ℝ)*t.val^(2+2*κ) = t.val^γ*t.val^κ := by
      rw [← Real.rpow_add t.property,← Real.rpow_add t.property]
      congr 1
      dsimp only [γ]
      ring
    calc
      _ = (C*k^(2+2*κ))*(t.val^γ*t.val^κ) := by rw [← heq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.rpow_nonneg t.property.le _) (Real.rpow_le_one t.property.le ht₁ hκ.le))
        (by positivity)
  have hf₀ := abs_sub_le (D t) (F r₀) (0:ℝ)
  simp only [sub_zero] at hf₀
  have hfinal := hf₀.trans (add_le_add ((herr r₀ hδr t).trans hinit) hs)
  rw [hscale] at hfinal
  have hM' : M ≤ M*t.val^γ := le_mul_of_one_le_right hM (by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos t.property ht₁ hγ.le)
  refine hfinal.trans ?_
  calc
    _ ≤ _ + (M*t.val^γ + L*(k^γ*t.val^γ)*(1-(2:ℝ)^γ)⁻¹) :=
      add_le_add le_rfl (add_le_add hM' le_rfl)
    _ = _ := by ring

theorem near_plane_of_forecast (hz : z ∈ fixedEigen s ho 3) (hl : Lowest z)
    (he : radius e = 1) {b : Spacing} (hb : b.val ≤ 1)
    (hκ : 0 < κ) (hκ' : κ < 1/2) (hδ : 0 < δ) (hδ' : δ ≤ 1/16)
    (hδκ : 8*δ ≤ (16:ℝ)^(-(2+κ)/κ)) (hC : 0 ≤ C)
    (D : Spacing → ℝ) (B : Spacing → Radial.Ambient Q)
    (hB : ∀ r : Spacing, r.val ≤ b.val → B r ∈ Radial.exterior s x (quarterAperture r))
    (hBnorm : ∀ r : Spacing, r.val ≤ b.val → ‖B r‖ ≤ 3)
    (herr : ∀ r : Spacing, r.val ≤ b.val → ∀ u : Spacing,
      |D u-⟪insertion s h z (u.val • e+x) (halfHeight u),B r⟫| ≤
        C*(u.val^3)⁻¹*r.val^(2+2*κ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : Spacing, t.val ≤ δ*b.val/4 → |D t| ≤ K*t.val^(-1+κ) := by
  obtain ⟨hK,hbound⟩ := near_plane_bound_of_forecast s h ho (x := x) hz hl he hb hκ hκ'
    hδ hδ' hδκ hC D B hB hBnorm herr
  exact ⟨_,hK,hbound⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
