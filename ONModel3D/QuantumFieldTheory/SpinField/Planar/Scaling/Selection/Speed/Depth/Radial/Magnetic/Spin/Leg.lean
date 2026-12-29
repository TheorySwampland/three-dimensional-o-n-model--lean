module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Nearby.One
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The radial image of one real magnetic insertion is odd.
Its magnetic pairing is the mass of the test times the radial scale factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical hiding halfTurn
open Filter MeasureTheory Stress QFTInfra.Foundation
open QFTInfra.CFT (inversion)
open Letter.Packet.Field.Annulus.Symmetry (action action_half halfTurn)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Stress.Geometry
open Stress.Fusion.Odd
open Stress.Insertion.Radial (Good state vector vector_eq_state inv_ne inv_radius)
open Stress.Multiple.Expansion.Window (Block Valid window integrable window_inner)
open Stress.Shear.Net.Window (Atom raw placed radial radial_eq unitTest unit_support unit_compact
  unit_apply unplace interior_of_valid)
open Letter.Packet.Field.Radial (System inward inward_single)
open scoped Classical RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) {ψ : RealTest} {r : Spacing}
local notation "K" => normalizedKernel Q
local notation "G" => magneticExtension K

variable (i : Fin 2) (hψ : HasCompactSupport ⇑ψ) (h₀ : 0 ∉ tsupport ⇑ψ)
  (hr : ∀ x ∈ tsupport ⇑ψ, Critical.Interaction.radius x < r.val)

include hψ h₀ hr in
private theorem legValid {Δ : ℝ} : Valid (fun _ : Fin 1 => unitTest Δ r 0 ψ) := by
  refine ⟨fun _ => unit_compact Δ r 0 hψ,fun _ x hx => ?_,fun a b hab => ?_⟩
  · have hy : r.val • x ∈ tsupport ⇑ψ := by
      simpa only [Set.mem_preimage,add_zero] using unit_support Δ r 0 ψ hx
    refine ⟨fun he => h₀ (by simpa only [he,smul_zero] using hy),?_⟩
    have hb := hr _ hy
    rw [Stress.Geometry.interaction_radius,Stress.Geometry.radius_smul r.property.le] at hb
    exact (mul_lt_iff_lt_one_right r.property).mp hb
  exact (hab (Subsingleton.elim a b)).elim

private def legAtom (Δ : ℝ) (i : Fin 2) (hψ : HasCompactSupport ⇑ψ)
    (h₀ : 0 ∉ tsupport ⇑ψ) (hr : ∀ x ∈ tsupport ⇑ψ, Critical.Interaction.radius x < r.val) : Atom :=
  ⟨(⟨1,fun _ => i,fun _ => ψ⟩ : Block).map (unitTest Δ r 0),
    interior_of_valid (legValid hψ h₀ hr)⟩

private theorem leg_placed :
    placed s.regular.products Δ 0 r (legAtom Δ i hψ h₀ hr) = leg s i ψ :=
  congrArg (raw s.regular.products) (unplace Δ r 0 (⟨1,fun _ => i,fun _ => ψ⟩ : Block))

private theorem leg_inward :
    inward s 0 r ⟨leg s i ψ,leg_interior s i hψ h₀ hr⟩ =
      window G Δ (fun _ : Fin 1 => i) (fun _ => unitTest Δ r 0 ψ) := by
  rw [inward_single s 0 r _ (legAtom Δ i hψ h₀ hr) (leg_placed s i hψ h₀ hr).symm]
  exact radial_eq s.geometry.conformal (legValid hψ h₀ hr)

private theorem single_odd (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    (x : Config 2 1) :
    action s ho halfTurn (state G Δ (fun _ => i) x) = -state G Δ (fun _ => i) x := by
  by_cases hx : Good x
  · have hv : vector G Δ (hx.word (fun _ => i)) = state G Δ (fun _ => i) x :=
      vector_eq_state G Δ _
    rw [← hv,action_half]
    change (-1 : ℝ)^1 • _ = _
    rw [pow_one,neg_one_smul]
  · simp [state,hx]

theorem leg_odd (ho : Interaction.OrthogonalLaw (normalizedLaw Q)) :
    let x := inward s 0 r ⟨leg s i ψ,leg_interior s i hψ h₀ hr⟩
    action s ho halfTurn x = -x := by
  dsimp only
  rw [leg_inward s i hψ h₀ hr]
  let f (y : Config 2 1) :=
    (∏ k : Fin 1, unitTest Δ r 0 ψ (y k)) • state G Δ (fun _ => i) y
  let T := (action s ho halfTurn).toContinuousLinearEquiv.toContinuousLinearMap
  have hf : Integrable f := integrable s.geometry.conformal _ (legValid hψ h₀ hr)
  change T (∫ y, f y) = -(∫ y, f y)
  rw [← T.integral_comp_comm hf,← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change action s ho halfTurn (f y) = -f y
  dsimp only [f]
  rw [map_smul,single_odd,smul_neg]

include s in
private theorem single_magnet {x : Config 2 1} (hx : Good x) (j : Fin 2) :
    ⟪state G Δ (fun _ : Fin 1 => i) x,Magnet.state K Δ j⟫ =
      if j = i then 1 else 0 := by
  by_cases hzero : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hzero
    simpa using Chain.Scale.Nearby.one_point s.geometry hx
  let w := hx.word (fun _ => i)
  have he : ⟪vector G Δ w,Magnet.state K Δ j⟫ = (w.scale Δ)⁻¹ * Layer.readZero K w j :=
    tendsto_nhds_unique (tendsto_const_nhds.inner (𝕜 := ℝ) (s.geometry.limit j))
      (s.geometry.read j w)
  rw [vector_eq_state] at he
  refine he.trans ?_
  have hs : w.scale Δ = radius (x 0) ^ (2*Δ) := Fin.prod_univ_one _
  have hl : Fin.append (fun _ : Fin 1 => i) (fun _ : Fin 1 => j) = ![i,j] := by
    funext k
    fin_cases k <;> rfl
  have hp : Fin.append (fun k : Fin 1 => inversion (x k))
      (fun _ : Fin 1 => (0 : Point 2)) = ![inversion (x 0),0] := by
    funext k
    fin_cases k <;> rfl
  have hu : Layer.readZero K w j = if i = j then radius (inversion (x 0)) ^ (-2*Δ) else 0 := by
    change K 2 (Fin.append (fun _ : Fin 1 => i) (fun _ : Fin 1 => j))
      (Fin.append (fun k : Fin 1 => inversion (x k)) (fun _ : Fin 1 => (0 : Point 2))) = _
    erw [hl,hp,s.geometry.pair i j _ _ (inv_ne (hx.2.1 0)),sub_zero]
    rfl
  have hₓ := radius_pos (hx.2.1 0)
  rw [hu,hs,inv_radius (hx.2.1 0),Real.inv_rpow hₓ.le,neg_mul,Real.rpow_neg hₓ.le,inv_inv]
  by_cases hij : j = i
  · subst j
    simp [inv_mul_cancel₀ (Real.rpow_pos_of_pos hₓ (2*Δ)).ne']
  · simp [hij,Ne.symm hij]

private theorem unit_integral (Δ : ℝ) (r : Spacing) (ψ : RealTest) :
    (∫ x, unitTest Δ r 0 ψ x) = r.val ^ (-Δ) * ∫ x, ψ x := by
  simp only [unit_apply,add_zero]
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x => ψ x) r.val (hR := r.property.le),
    hd,smul_eq_mul,← mul_assoc,← mul_inv,← Real.rpow_natCast r.val 3,
    ← Real.rpow_add r.property]
  push_cast
  rw [show Δ-3+(3:ℝ) = Δ by ring,← Real.rpow_neg r.property.le]

theorem leg_pair (j : Fin 2) :
    ⟪inward s 0 r ⟨leg s i ψ,leg_interior s i hψ h₀ hr⟩,Magnet.state K Δ j⟫ =
      if j = i then r.val ^ (-Δ) * (∫ x, ψ x) else 0 := by
  rw [leg_inward s i hψ h₀ hr,window_inner s.geometry.conformal _ (legValid hψ h₀ hr)]
  let c : ℝ := if j = i then 1 else 0
  let f := unitTest Δ r 0 ψ
  have he : (∫ y : Config 2 1, (∏ k : Fin 1, f (y k)) *
      ⟪state G Δ (fun _ => i) y,Magnet.state K Δ j⟫) = ∫ y : Config 2 1, f (y 0) * c := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [Fin.prod_univ_one]
    by_cases hy : f (y 0) = 0
    · rw [hy,zero_mul,zero_mul]
    have hb := (legValid (Δ := Δ) hψ h₀ hr).good (x := y) (fun k => by
      have hk : k = 0 := Subsingleton.elim _ _
      rw [hk]
      exact subset_tsupport f hy)
    rw [single_magnet s i hb j]
  have hu : (∫ y : Config 2 1, f (y 0) * c) = ∫ x, f x * c :=
    (volume_preserving_piUnique (fun _ : Fin 1 => Point 2)).integral_comp' (fun x => f x * c)
  rw [he,hu,integral_mul_const,unit_integral]
  by_cases hij : j = i <;> simp [c,hij]

theorem leg_pair_pos (hm : 0 < ∫ x, ψ x) :
    0 < ⟪inward s 0 r ⟨leg s i ψ,leg_interior s i hψ h₀ hr⟩,Magnet.state K Δ i⟫ := by
  rw [leg_pair s i hψ h₀ hr]
  simpa using mul_pos (Real.rpow_pos_of_pos r.property (-Δ)) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
