module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Sensor

/-! Record the actual spin supports of every node. Disjointness of the
finest supports propagates through each complete layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset MeasureTheory Reference
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child combine iterate iterate_read push)
open UniqueCFT.Report (Law)
open StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open scoped Classical

variable {B : Type} [Fintype B] [Nonempty B]
    {m i k ℓ : ℕ} {L R : Layout m} {H : Word B m → Law B}
    {r : Rows L B} {v : Rows R B} {z : Site} {P : Sensor B 0 ℓ}

open Stress.Fixed.Construction.Mesh.Root.Block (index tile center width)
open Recovery.Layer.Band.Tree (extent tile_combine combine_assoc)
open StatisticalMechanics

abbrev Pins (R : Layout m) := ↥R.leaf × ↥(box m) → Finset Site

namespace Pins

variable (S : Pins R)

def patch : ℕ → Site → Finset Site
  | 0, z => if h : z ∈ R.leaf then univ.biUnion (fun d => S (⟨z,h⟩,d)) else ∅
  | i+1, z => univ.biUnion fun d => patch i (R.down i z d)

def Separated : Prop := ∀ x y w, w ∈ S x → w ∈ S y → x = y

variable {S}

theorem Separated.unique (h : S.Separated) (hl : R.Separate) {x y w : Site}
    (hx : (i,x) ∈ R.nodes) (hy : (i,y) ∈ R.nodes)
    (h₁ : w ∈ S.patch i x) (h₂ : w ∈ S.patch i y) : x = y := by
  induction i generalizing x y with
  | zero =>
    rw [patch,dite_eq_left ((R.base x).mp hx)] at h₁
    rw [patch,dite_eq_left ((R.base y).mp hy)] at h₂
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp h₁
    obtain ⟨e,_,he⟩ := mem_biUnion.mp h₂
    exact congrArg (fun z : ↥R.leaf × ↥(box m) => z.1.val) (h _ _ _ hd he)
  | succ i ih =>
    obtain ⟨d,_,hd⟩ := mem_biUnion.mp h₁
    obtain ⟨e,_,he⟩ := mem_biUnion.mp h₂
    exact (hl i x y hx hy d e (ih (R.closed _ _ hx d) (R.closed _ _ hy e) hd he)).1

def Reads (S : Pins R) (v : Rows R B) :=
  ∀ z d (η ξ : Pattern 2 R.region), (∀ j : ↥R.region, j.val ∈ S (z,d) → η j = ξ j) →
    v.sensor z d η = v.sensor z d ξ

theorem Reads.same (h : S.Reads v) (H : Word B m → Law B) {σ τ : SpinConfiguration 2}
    (hz : (i,z) ∈ R.nodes) (he : ∀ w ∈ S.patch i z, σ w = τ w) :
    v.output H (read R.region σ) i z = v.output H (read R.region τ) i z := by
  induction i generalizing z with
  | zero =>
    have h₀ := (R.base z).mp hz
    rw [Rows.output,Rows.output,Rows.start,Rows.start,dite_eq_left h₀,dite_eq_left h₀]
    refine congrArg (fun K => (Law.array K).bind H) (funext fun d => h _ _ _ _ ?_)
    intro j hj
    refine he j.val ?_
    rw [patch,dite_eq_left h₀]
    exact mem_biUnion.mpr ⟨d,mem_univ _,hj⟩
  | succ i ih =>
    rw [Rows.output,Rows.output]
    refine congrArg (fun K => (Law.array K).bind (v.rule i z)) (funext fun d => ?_)
    exact ih (R.closed _ _ hz d) (fun w hw => he _ (mem_biUnion.mpr ⟨d,mem_univ _,hw⟩))

end Pins

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
