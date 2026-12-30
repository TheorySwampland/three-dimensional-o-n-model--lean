module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Oracle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Read

/-! Keep the finite noisy panel as a separate coordinate of the
joint law. Predictions on the remote spins depend only on this
coordinate and the prescribed ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Equator.Window Ramp
open Ramp.White (Sample same)
open NonGaussian (betaChi)
open Recovery.Relay.Label
open Thermal.Infrared.Panel.Coupling (spins)
open scoped Classical Topology

namespace Screen

variable {ν : ProbabilityMeasure Patch.Spin} {X d : ℝ} {U : Ramp.Panel}
    {A K Y : Finset Site} {t : Dual.Test Sample} {T : Type}
    [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] {g : Patch.Spin → T}

abbrev Output (U : Ramp.Panel) := ↥U.support × Fin 2 → ℝ

def view (U : Ramp.Panel) (p : Sample) : Output U := White.panel U p.2

def observation (ν : ProbabilityMeasure Patch.Spin) (X : ℝ) (U : Ramp.Panel) :=
  (White.law ν X).map (fun p => (view U p,p.1))

theorem view_measurable (U : Ramp.Panel) : Measurable (view U) :=
  (White.measurable_panel _).comp measurable_snd

theorem view_equal {p q : Sample} (h : ∀ j ∈ U.read, same j p q) :
    view U p = view U q := by
  funext i
  have he : p.2 (i.1.val,U.weight i.1.val) = q.2 (i.1.val,U.weight i.1.val) :=
    h _ (Finset.mem_image_of_mem _ i.1.property)
  exact congrFun he i.2

theorem view_local (X : ℝ) (U : Ramp.Panel) (w : White.Tag → Ramp.Channel.Vector) :
    DependsOn (fun σ => view U (White.record X (σ,w))) (U.support : Set Site) := by
  intro σ τ h
  funext i
  simp only [view,White.panel,White.record,White.signal,Ramp.Channel.signal,h _ i.1.property]

def fill (U : Ramp.Panel) (q : Output U × Patch.Spin) : Sample :=
  (q.2,fun j k => if h : j.1 ∈ U.support then q.1 (⟨j.1,h⟩,k) else 0)

theorem fill_measurable (U : Ramp.Panel) : Measurable (fill U) := by
  refine measurable_snd.prodMk (Measurable.of_eval fun j => Measurable.of_eval fun k => ?_)
  by_cases h : j.1 ∈ U.support
  · simp only [dite_eq_left h]
    exact (measurable_pi_apply _).comp measurable_fst
  simp only [dite_eq_right h]
  exact measurable_const

def remote (U : Ramp.Panel) (Y : Finset Site) (t : Dual.Test Sample) (g : Patch.Spin → T) (i : T) :=
  probability (spins Y) t (g ∘ Prod.fst) i ∘ fill U

omit [Fintype T] in
theorem remote_measurable (hg : Measurable g) (i : T) :
    Measurable (remote U Y t g i) :=
  (probability_measurable _ _ (hg.comp measurable_fst) _).comp (fill_measurable _)

theorem remote_split (Y : Finset Site) (t : Dual.Test Sample) (hg : Measurable g)
    (w : Output U) : Split (fun i σ => remote U Y t g i (w,σ)) := by
  refine ⟨fun i => ⟨(remote_measurable hg i).comp (measurable_const.prodMk measurable_id),
    fun σ => ⟨probability_nonneg ..,?_⟩⟩,fun σ => ?_⟩
  · exact (le_abs_self _).trans (probability_bound hg i (fill U (w,σ)))
  exact probability_sum (spins Y) t (hg.comp measurable_fst) (fill U (w,σ))

omit [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] in
theorem remote_scope (ht : Dual.Uses same ((truth K ∪ U.read) ∪ truth Y) t.f)
    (hg : DependsOn g (Y : Set Site)) (w : Output U) (i : T) :
    DependsOn (fun σ => remote U Y t g i (w,σ)) (K : Set Site) := by
  intro σ τ h
  refine probability_uses (spins Y) t ht (g := g ∘ Prod.fst)
    (fun p q he => hg fun j hj => he _ ((mem_truth _ _).mpr hj)) i
      (fill U (w,σ)) (fill U (w,τ)) ?_
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
    exact h x hx
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
  rfl

omit [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] in
theorem remote_value (ht : Dual.Uses same ((truth K ∪ U.read) ∪ truth Y) t.f)
    (hg : DependsOn g (Y : Set Site)) (i : T) (p : Sample) :
    probability (spins Y) t (g ∘ Prod.fst) i p = remote U Y t g i (view U p,p.1) := by
  refine probability_uses (spins Y) t ht (g := g ∘ Prod.fst)
    (fun p q he => hg fun j hj => he _ ((mem_truth _ _).mpr hj)) i p (fill U (view U p,p.1)) ?_
  intro j hj
  rcases Finset.mem_union.mp hj with hj | hj
  · obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hj
    rfl
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hj
  funext k
  simp [fill,view,White.panel,hx]

end Screen

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
