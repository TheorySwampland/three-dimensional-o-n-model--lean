module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Summation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Reversal

/-! On real graph classes the reflected first registration has exactly
the reflected value. This is true even when the pooling enumerations differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
open Reference Translation.Vacuum
open Reflected (reflect)
local notation "Φ" => (Reflected.change (E := E) Reflected.action)

open Grid.Orbit (Step)
variable {s : Step M E U n b ha k c D B p δ R Z H L C}
    {i : Finset (Cell (n*b))}
attribute [local irreducible] Geometry.source Cost.Stage.dispatch
open Orbit (mirror spatial)
open Spherical.Projection.Registration (vacuum)
open Seed.Cap.Occupied
open Pressure.Convolution (Carried lift)
variable (h : Orbit.Mirrored s)
local notation "X₁" => (s.x.axis s.m s.he)
local notation "R₁" => (Canvas.Reversal.isometry (spatial (n*b) ha E))
local notation "R₀" => (Canvas.Reversal.isometry (spatial n ha E))
local notation "G₁" => blocks (contact (n*b) A ha)
local notation "S₁" => active (n*b) A ha
local notation "A₁" => atoms (blocks (contact (n*b) A ha)) (active (n*b) A ha)
open Spherical.Projection.Carrier (total)
variable (r : ℝ)

private theorem flip_lift (M : Model F) {t : ℝ} (ht : 0 < t) (r : ℝ) (z : W₀) :
    lift M ht r (Spherical.Projection.Carrier.total (Φ z)) =
      Convolution.reversal M r (lift M ht r (Spherical.Projection.Carrier.total z)) := by
  rw [Reflected.change_total,Convolution.reversal_lift]
  rfl

include h in
theorem initial (v : Body (n*b) ha (W₀)) (u : Cluster (n*b)) :
    Reading.before s.w r ((X₁).image ((R₁) v)) (moved u) =
      Convolution.reversal M r (Reading.before s.w r ((X₁).image v) u) := by
  unfold Reading.before Translation.Vacuum.part
  by_cases hd : admitted (G₁) (S₁) u
  · erw [ite_eq_left (admissible hd),ite_eq_left hd,moved,
      prod_image (object_twice (n*b)).injective.injOn,map_prod]
    refine prod_congr rfl fun j _ => ?_
    erw [ordinary h]
    exact flip_lift _ _ _ _
  have hn : ¬ admitted (G₁) (S₁) (moved u) := by
    intro he
    have hm := admissible he
    rw [moved_twice] at hm
    exact hd hm
  erw [ite_eq_right hn,ite_eq_right hd,map_zero]

theorem moved_point (i : Cell n) : moved {.inl {i}} = {.inl {i.mirror}} := by
  rw [moved,image_singleton]
  exact congrArg (fun j => ({Sum.inl j} : Cluster n)) (Orbit.mirror_singleton i)

def Valid (s : Step M E U n b ha k c D B p δ R Z H L C)
    (v : Body (n*b) ha (Carrier.Common E)) :=
  ∀ j ∈ atoms (blocks (contact (n*b) A ha)) (active (n*b) A ha),
    Carried (M.Valid Cell.center (1/((n*b:ℕ):ℝ)) (Cost.visible j))
      (Spherical.Projection.Carrier.total ((s.x.axis s.m s.he).image v j))

include h in
theorem branch (v : Body (n*b) ha (W₀)) (hv : Valid s v) (hv' : Valid s ((R₁) v))
    {u : Cluster (n*b)} (hu : u ∈ source n b A ha) (e : Bool) :
    lift M (Reading.step_pos s.w.width) r (Spherical.Projection.Carrier.total
      (Reading.placed (Draw.stage s.w s.a (!e)) ((X₁).image ((R₁) v)) (moved u))) =
      Convolution.reversal M r (lift M (Reading.step_pos s.w.width) r
        (Spherical.Projection.Carrier.total
          (Reading.placed (Draw.stage s.w s.a e) ((X₁).image v) u))) := by
  by_cases hs : ∃ i : Cell (n*b), u = {.inl {i}}
  · obtain ⟨i,rfl⟩ := hs
    have hh : (X₁).image ((R₁) v) (.inl {i.mirror}) = Φ ((X₁).image v (.inl {i})) := by
      have he := ordinary h v (.inl {i})
      change (X₁).image ((R₁) v) (.inl (mirror {i})) = _ at he
      rwa [Orbit.mirror_singleton] at he
    erw [moved_point,Reading.placed_one s.x,Reading.placed_one s.x,hh]
    have he := h.point i ((X₁).image v (.inl {i}))
    erw [← he]
    exact flip_lift _ _ _ _
  have hs' (i : Cell (n*b)) : moved u ≠ {.inl {i}} := by
    intro he
    exact hs ⟨i.mirror,(moved_twice u).symm.trans
      ((congrArg moved he).trans (moved_point i))⟩
  have hh := (Reading.unchanged (Draw.stage s.w s.a e) r ((X₁).image v)
    hv hu (not_exists.mp hs)).2
  have hh' := (Reading.unchanged (Draw.stage s.w s.a (!e)) r ((X₁).image ((R₁) v))
    hv' (domain hu) hs').2
  exact hh'.trans ((initial h r v u).trans (congrArg (Convolution.reversal M r) hh.symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection
end
