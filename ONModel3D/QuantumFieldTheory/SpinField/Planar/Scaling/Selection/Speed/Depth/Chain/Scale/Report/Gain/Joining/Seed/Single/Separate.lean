module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Promote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single.Retain
import Mathlib.Tactic.Ring

/-! After thinning, the lifted marks are valid as a root batch in
the actual larger survey. Its ancestor cost needs no assumption
on the original separation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield Shield.Layer Shield.Lattice
open scoped Classical ProbabilityTheory

open Joining.Experiment (Layout)
open Layer.Issue (source)
open Layer (Pixel)
variable {m n ℓ v R k : ℕ} {L : Layout m} {o : Space}
    {B U : Type}
local notation "L₁" => L.grow (k+1)
local notation "w" => Layout.radius m ℓ (k+1)
local notation "T₀" => Query L n (w) 0 v R o
local notation "T₁" => Query (L₁) n ℓ (k+1) v (8*R) o

open LayerBridge.Exterior (read)
open Shield.Lattice (Scene)
open Frontier.Letter.Physical (common)
variable {σ : Layer.Sensor L} {σ₁ : Layer.Sensor ((L.grow (k+1)))}
    {g : Scene L ((Layout.radius m ℓ (k+1))) 0 v R o σ}
    {g₁ : Scene ((L.grow (k+1))) ℓ (k+1) v (8*R) o σ₁}
    {mask : Issue L n → Prop} {mask₁ : Issue ((L.grow (k+1))) n → Prop}
    {u : (Query L n ((Layout.radius m ℓ (k+1))) 0 v R o)} {d : ℕ}

variable {I : Finset ((Query L n ((Layout.radius m ℓ (k+1))) 0 v R o))} {k₀ last : ℕ} {α δ β : ℝ}
local notation "c₀" => (fun u : T₀ => point L (w) 0 (source u.val))
local notation "c₁" => (fun u : T₁ => point (L₁) ℓ (k+1) (source u.val))

theorem apart (hs : (I : Set _).Pairwise (g.mesh mask).apart) :
    (I : Set _).Pairwise (Apart (c₀) (40*R)) := by
  intro i hi j hj hn
  have hd := hs hi hj hn
  change 40*R*(size m (w) 0 (L.level (source i.val)) + size m (w) 0 (L.level (source j.val))) < _ at hd
  rw [Nat.eq_zero_of_le_zero i.property.1,Nat.eq_zero_of_le_zero j.property.1,size_self] at hd
  unfold Apart
  rw [show 2*(40*(R:ℝ)) = 40*R*(1+1) by ring]
  exact hd

theorem lifted (hs : (I : Set _).Pairwise (Apart (c₀) (8*(40*R)))) :
    ((I.map up : Finset (T₁)) : Set _).Pairwise (g₁.mesh mask₁).apart := by
  intro i hi j hj hn
  obtain ⟨i,hi₀,rfl⟩ := mem_map.mp hi
  obtain ⟨j,hj₀,rfl⟩ := mem_map.mp hj
  have hd := hs hi₀ hj₀ (fun he => hn (congrArg up he))
  change 40*((8*R:ℕ):ℝ)*(size m ℓ (k+1) (k+1)+size m ℓ (k+1) (k+1)) <
    dist (point (L₁) ℓ (k+1) (source (up i).val)) (point (L₁) ℓ (k+1) (source (up j).val))
  rw [same,same,size_self]
  push_cast
  rw [show 40*(8*(R:ℝ))*(1+1) = 2*(8*(40*R)) by ring]
  exact hd

theorem roots (c : Choice (8*R) (ranks n (8*R)) k₀ α δ β)
    (hs : (I : Set _).Pairwise (Apart (c₀) (8*(40*R)))) :
    Frontier.Batch (course (folder c g₁.positive g₁.raised mask₁) 1 last) 0 (I.map up) := by
  refine batch g₁ c mask₁ (lifted hs) ?_
  intro i hi
  obtain ⟨i,hi₀,rfl⟩ := mem_map.mp hi
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Single
end
