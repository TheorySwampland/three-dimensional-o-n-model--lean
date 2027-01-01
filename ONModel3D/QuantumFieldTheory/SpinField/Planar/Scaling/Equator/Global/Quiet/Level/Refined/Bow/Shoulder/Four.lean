module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Twin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Complete

/-! Collect the four shoulder tests at one point before pairing
the two endpoints. Two local disk descriptions suffice, even when
they come from the same supporting disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set Metric
open Latitude (widths)
open Bow.Fan (Chart RimSet)
open Bow.Contact (constant Parts)

structure Four (θ w l : ℝ) (g : Chart) (X Y : ℝ → Set ℂ) (p : ℝ → ℂ) : Prop where
  left : Fan.Shoulder constant θ w l p X g.disk
  right : Fan.Shoulder constant θ w l p Y g.disk
  both : Fan.Shoulder constant θ w l p (fun r => X r ∩ Y r) g.disk
  either : Fan.Shoulder constant θ w l p (fun r => X r ∪ Y r) g.disk

variable {θ d b c u β w l : ℝ} {g : Chart} {X Y : ℝ → Set ℂ} {p : ℝ → ℂ}

theorem parts (h : ∀ r ∈ widths, RimSet w (X r) (Y r) (g.disk r))
    (h₁ : Four θ w l g X Y g.start) (h₂ : Four θ w l g X Y g.finish) :
    Parts θ w l g X Y :=
  ⟨h,⟨h₁.left,h₂.left⟩,⟨h₁.right,h₂.right⟩,⟨h₁.both,h₂.both⟩,⟨h₁.either,h₂.either⟩⟩

theorem first : Between X Y X :=
  fun _ _ => ⟨inter_subset_left,subset_union_left⟩

theorem second : Between X Y Y :=
  fun _ _ => ⟨inter_subset_right,subset_union_right⟩

theorem inside : Between X Y (fun r => X r ∩ Y r) :=
  fun _ _ => ⟨Subset.rfl,fun _ hx => .inl hx.1⟩

theorem outside : Between X Y (fun r => X r ∪ Y r) :=
  fun _ _ => ⟨fun _ hx => .inl hx.1,Subset.rfl⟩

theorem Pin.four (h : Pin θ d u β w l g X Y p b) (k : Pin θ d u β w l g X Y p c)
    (he : ∀ r ∈ widths, ∀ x : ℂ, dist x (p r) ≤ 4*l →
      (x ∈ X r ↔ x ∈ cap (θ,r) d b) ∧ (x ∈ Y r ↔ x ∈ cap (θ,r) d c)) :
    Four θ w l g X Y p := by
  refine ⟨h.one first (fun _ hr _ hx => (he _ hr _ hx).1),
    k.one second (fun _ hr _ hx => (he _ hr _ hx).2),
    h.twins k inside (e := false) ?_,h.twins k outside (e := true) ?_⟩
  · intro r hr x hx
    obtain ⟨ha,hb⟩ := he r hr x hx
    simp only [Terminal.face,Bool.false_eq_true,ite_false,mem_compl_iff,
      mem_inter_iff,ha,hb]
    exact not_and_or
  intro r hr x hx
  obtain ⟨ha,hb⟩ := he r hr x hx
  simp only [Terminal.face,ite_true,mem_union,ha,hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
