module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Block

/-! Projection of the pure word list. The complete printed
polynomial is read only after combining the individual magnetic
words. No pointwise state is required for an individual word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

variable {A : Type} [Fintype A] {Δ σ : ℝ}

open Recovery.Letter (Word)
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Mobius.Table (Clean state stretch)
open Mobius (Inner)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "L" => low Q Δ p
local notation "K" => normalizedKernel Q

def target (j : ℕ) := (motion X.m j).comp (X.m.π.comp X.m.f)

theorem onto (j : ℕ) : Function.Surjective (target X j) := by
  obtain ⟨C,_,he⟩ := propagation X.m
  obtain ⟨T,hT,_⟩ := he j
  intro y
  refine ⟨X.m.embed (T.symm y),?_⟩
  change motion X.m j (X.m.π (X.m.f (X.m.embed (T.symm y)))) = _
  rw [X.m.project]
  apply X.m.injective
  rw [motion_read,← hT,T.apply_symm_apply]

theorem insert_clean (x : κ → ℝ) : Graph.insert X.k x ∈ Clean (Inner 0 1) :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (X.valid.linear.inside i)

theorem projected (x : κ → ℝ) (j : ℕ) :
    X.m.π (state K Δ (stretch Δ (scale X.F j).val (Graph.insert X.k x))) = target X j x := by
  have he (n : ℕ) : state K Δ ((Graph.unitStep X.F Δ ^ n) (Graph.insert X.k x)) =
      (X.m.t^n) (X.m.f x) := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero]
      change state K Δ (∑ i, x i • X.k.inner i) = X.m.f x
      rw [X.valid.linear.synth,map_sum]
      exact sum_congr rfl fun _ _ => map_smul _ _ _
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,pow_succ' X.m.t,mul_apply_eq_comp,← ih]
      rw [X.dilation]
      exact Mobius.Table.state_stretch X.valid.geometry.conformal X.valid.geometry.bounded
        ⟨inv_pos.mpr X.F.ratio.property,inv_le_one_of_one_le₀ X.F.ratio_ge⟩
        (Graph.shrink_inner (insert_clean X x) n)
  rw [Slot.scale_val,← inv_pow,← Graph.unit_eq,he,Graph.Model.through]
  rfl

theorem related (hs : Size X.F r j n) (hm : 8 ≤ m)
    (hf : ∀ i, Fits X.F u r m j n (X.F.ends.inner i)) (x : κ → ℝ) :
    Graph.Related K Δ X.k X.m.a η (fun _ => True)
      (graph X.h r m j n (pure X.h X.c j n Δ) x)
      (image X.F r j m Δ (Graph.insert X.k x)) := by
  rw [graph,fold_apply]
  change Graph.Related _ _ _ _ _ _ _
    (image X.F r j m Δ (∑ i, x i • X.k.inner i))
  rw [map_sum]
  refine Graph.Related.sum _ fun i _ => ?_
  rw [map_smul,← X.valid.prints.inner i,map_sum]
  refine Graph.Related.smul _ (Graph.Related.sum _ fun a _ => ?_)
  rw [map_smul,wordGraph,dite_eq_left (hf a)]
  exact .smul _ (word X.h X.c hs hm (hf a) (X.h.fit.low a))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
