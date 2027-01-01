module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Step

/-! The exact private update inherits the signed color symmetry of the selected channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Network Network.Flow Finset
open Slot (Mass)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
  (Group3 Signed site)
open Letter.Packet.Field.Symmetry (Compatible)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Network.Flow.Frame κ}
    {u Δ σ : ℝ} {m : ℕ} (S : Report.Step F u Δ σ m A Θ)
    (K : Reference.Channel (width m) A)
    (ρ : Group3 →* Equiv.Perm A) (hk : Compatible ρ K) (g : Signed (Fin 2))
local notation "I" => Child m S.r
local notation "τ" => ρ (1,g)
local notation "E" => (A → Mass F u)

theorem fill_map (c : A) (a : I → A) (f : A → A) (x : Site) :
    fill (f c) (f ∘ a) x = f (fill c a x) := by
  by_cases h : ∃ i, position m S.r i = x
  · obtain ⟨i,rfl⟩ := h
    rw [fill,fill,(position_inj m S.r).extend_apply,(position_inj m S.r).extend_apply]
    rfl
  rw [fill,fill,Function.extend_apply' _ _ _ h,Function.extend_apply' _ _ _ h]

include hk

theorem probability_action (c : A) (a : I → A) :
    probability K (τ c) (τ ∘ a) = probability K c a := by
  have he := hk (1,g) (fill (τ c) (τ ∘ a)) 0 (τ c)
  have hb : site (1,g).1 = 1 := map_one _
  have hx : Meet.Restart.Layer.relabel (site (1,g).1) τ (fill (τ c) (τ ∘ a)) = fill c a := by
    funext i
    rw [Meet.Restart.Layer.relabel,hb,Equiv.Perm.one_apply,fill_map S,Equiv.symm_apply_apply]
  rw [hx,hb,Equiv.Perm.one_apply,Equiv.symm_apply_apply] at he
  have h₀ (y : Site → A) : K.input y 0 = fun j => y j.val := by
    funext i
    rw [Reference.Channel.input,smul_zero,zero_add]
  rw [h₀,h₀] at he
  exact he.symm

variable {v : ℝ} (L : Placement.Layout F u v (Report.zone m S.r).card) (η : Wide)

def process (Y : E) (c : A) : Mass F v :=
  ∑ a : I → A, probability K c a • L.product η S.protect S.region.small (fun i => Y (a i))

theorem update_action (Y : E) :
    Initial.Orbit.action ρ g (process S K L η Y) = process S K L η (Initial.Orbit.action ρ g Y) := by
  let e : (I → A) ≃ (I → A) := Equiv.arrowCongr (Equiv.refl I) τ
  funext c
  rw [Initial.Orbit.action_apply,process,process,map_sum,← e.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  change Mark.Orbit.push g⁻¹ (probability K (τ c) (τ ∘ a) • _) = _
  rw [probability_action S K ρ hk g,map_smul,push_product]
  rfl

theorem update_fixed (Y : E) (hy : Initial.Orbit.project ρ Y = Y) :
    Initial.Orbit.project ρ (process S K L η Y) = process S K L η Y := by
  have hh (s : Signed (Fin 2)) : Initial.Orbit.action ρ s Y = Y := by
    rw [← hy,Initial.Orbit.fixed]
  rw [Initial.Orbit.project_apply]
  simp_rw [update_action S K ρ hk,hh]
  exact Initial.Orbit.mean _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
