module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Slice

/-!
# Coordinate trace and the local maximum principle

Only the three line restrictions are differentiated. Reflection in a
coordinate plane reverses one parameter and preserves all three second
derivatives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace


def TraceAt (f : Space → ℝ) (x : Space) (a : ℝ) : Prop :=
  ∃ p : Fin 3 → ℝ, (∀ i, Second (fun r : ℝ => f (x + r • basis i)) (p i)) ∧ ∑ i, p i = a

namespace TraceAt

variable {f g : Space → ℝ} {x y : Space} {a b : ℝ} {i : Fin 3}

theorem nonpos (h : TraceAt f x a) (hm : IsLocalMax f x) : a ≤ 0 := by
  obtain ⟨p,hp,rfl⟩ := h
  refine Finset.sum_nonpos fun i _ => (hp i).nonpos ?_
  have ht : Tendsto (fun r : ℝ => x + r • basis i) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun r : ℝ => x + r • basis i) by fun_prop).tendsto 0
  filter_upwards [ht.eventually hm] with r hr
  simpa using! hr

theorem const (x : Space) (c : ℝ) : TraceAt (fun _ => c) x 0 :=
  ⟨fun _ => 0,fun _ => Second.const c,by simp⟩

theorem add (hf : TraceAt f x a) (hg : TraceAt g x b) :
    TraceAt (fun t => f t + g t) x (a+b) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p+q,fun i => (hp i).add (hq i),Finset.sum_add_distrib⟩

theorem sub (hf : TraceAt f x a) (hg : TraceAt g x b) :
    TraceAt (fun t => f t - g t) x (a-b) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p-q,fun i => (hp i).sub (hq i),Finset.sum_sub_distrib p q⟩

theorem scale (hf : TraceAt f x a) (c : ℝ) : TraceAt (fun t => c*f t) x (c*a) := by
  obtain ⟨p,hp,rfl⟩ := hf
  exact ⟨fun i => c*p i,fun i => (hp i).scale c,(Finset.mul_sum _ _ _).symm⟩

theorem sum {ι : Type*} (s : Finset ι) (u : ι → Space → ℝ)
    (hu : ∀ i ∈ s, TraceAt (u i) x 0) :
    TraceAt (fun t => ∑ i ∈ s, u i t) x 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const x 0
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hu
    simpa only [Finset.sum_insert hi,add_zero] using hu.1.add (ih hu.2)

theorem translate (u : Space) (hf : TraceAt f (u+x) a) :
    TraceAt (fun z => f (u+z)) x a := by
  obtain ⟨p,hp,he⟩ := hf
  exact ⟨p,fun i => by simpa only [add_assoc] using hp i,he⟩

end TraceAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
