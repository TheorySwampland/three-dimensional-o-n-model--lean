module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Graph
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Patch.Volume

/-! Restrict a finite XY graph to an induced subgraph by setting all
exterior radii to zero. On the smaller graph all original holding
times are retained. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Free

open MeasureTheory NonGaussian StatisticalMechanics PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Bridge (History run terminal hold record initial finish ordinary)
open scoped ENNReal

variable {V W E D : Type}

/-- Both orientations of each labelled bond are inherited from the
larger graph. Every bond internal to the image must be present. -/
structure Induced (g : Bridge.Graph V E) (G : Bridge.Graph W D)
    (ι : V ↪ W) (κ : E ↪ D) : Prop where
  left : ∀ e, G.left (κ e) = ι (g.left e)
  right : ∀ e, G.right (κ e) = ι (g.right e)
  coupling : ∀ e, G.coupling (κ e) = g.coupling e
  inside : ∀ d, G.left d ∈ Set.range ι → G.right d ∈ Set.range ι → d ∈ Set.range κ

structure Extension (ι : V ↪ W) (q : V → ℝ) (Q : W → ℝ) : Prop where
  value : ∀ i, Q (ι i) = q i
  outside : ∀ i ∉ Set.range ι, Q i = 0

variable {g : Bridge.Graph V E} {G : Bridge.Graph W D}
    {ι : V ↪ W} {κ : E ↪ D} {q : V → ℝ} {Q : W → ℝ}

theorem extend (ι : V ↪ W) (q : V → ℝ) :
    Extension ι q (Function.extend ι q 0) :=
  ⟨fun i => ι.injective.extend_apply _ _ i,fun i hi => Function.extend_apply' _ _ i hi⟩

theorem Extension.bounds (h : Extension ι q Q) (hq : 0 ≤ q) (hu : q ≤ 1) :
    0 ≤ Q ∧ Q ≤ 1 := by
  have hb (i) : 0 ≤ Q i ∧ Q i ≤ 1 := by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨x,rfl⟩ := hi
      rw [h.value]
      exact ⟨hq _,hu _⟩
    rw [h.outside _ hi]
    exact ⟨le_rfl,zero_le_one⟩
  exact ⟨fun i => (hb i).1,fun i => (hb i).2⟩

variable [DecidableEq V] [DecidableEq W]

theorem Extension.update (h : Extension ι q Q) (i : V) (t : ℝ) :
    Extension ι (Function.update q i t) (Function.update Q (ι i) t) := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j; simp
    rw [Function.update_of_ne (ι.injective.ne hj),Function.update_of_ne hj,h.value]
  · intro j hj
    rw [Function.update_of_ne (show j ≠ ι i from fun h' => hj ⟨i,h'.symm⟩),h.outside _ hj]

variable [Fintype E] [Fintype D]

theorem Induced.jump (h : Induced g G ι κ) (a b : V) :
    g.jump a b = G.jump (ι a) (ι b) := by
  rw [Bridge.Prediction.jump_sum,Bridge.Prediction.jump_sum]
  refine Fintype.sum_of_injective κ κ.injective _ _ ?_ ?_
  · intro f hf
    have h₁ : ¬(G.left f = ι a ∧ G.right f = ι b) :=
      fun e => hf (h.inside _ ⟨a,e.1.symm⟩ ⟨b,e.2.symm⟩)
    have h₂ : ¬(G.right f = ι a ∧ G.left f = ι b) :=
      fun e => hf (h.inside _ ⟨b,e.2.symm⟩ ⟨a,e.1.symm⟩)
    rw [ite_eq_right h₁,ite_eq_right h₂,zero_add]
  intro e
  simp only [h.left,h.right,h.coupling,ι.injective.eq_iff]

omit [DecidableEq V] [DecidableEq W] in
theorem Induced.angle (h : Induced g G ι κ) (hq : Extension ι q Q) (z : W → Circle) :
    XY.angleWeight g.charge (g.weaken q) 1 (z ∘ ι) =
      XY.angleWeight G.charge (G.weaken Q) 1 z := by
  unfold XY.angleWeight
  refine congrArg Real.exp <| Fintype.sum_of_injective κ κ.injective _ _ ?_ ?_
  · intro d hd
    by_cases hl : G.left d ∈ Set.range ι
    · have hr : G.right d ∉ Set.range ι := fun hr => hd (h.inside d hl hr)
      simp [Bridge.Graph.weaken,hq.outside _ hr]
    simp [Bridge.Graph.weaken,hq.outside _ hl]
  intro e
  have hc : G.charge (κ e) z = g.charge e (z ∘ ι) := by
    change z (G.left (κ e)) / z (G.right (κ e)) = _
    rw [h.left,h.right]
    rfl
  simp only [Bridge.Graph.weaken,h.coupling,h.left,h.right,hq.value,hc,Pi.one_apply]

variable [Fintype V] [Fintype W]

omit [DecidableEq V] [DecidableEq W] in
theorem Induced.vacuum (h : Induced g G ι κ) (hq : Extension ι q Q) :
    Bridge.vacuum g q = Bridge.vacuum G Q := by
  have hw := XY.continuous_angleWeight g.charge (g.weaken q) 1
  rw [Bridge.vacuum,Bridge.vacuum,XY.partition,XY.partition,
    ← Ring.Patch.integral_restrict ι hw]
  simp only [h.angle hq]

omit [DecidableEq V] [DecidableEq W] in
theorem Induced.response (h : Induced g G ι κ) (hq : Extension ι q Q) (a b : V) :
    Bridge.response g q a b = Bridge.response G Q (ι a) (ι b) := by
  let f := XY.realTest (XY.evaluation a / XY.evaluation b) 1
  have hw := XY.continuous_angleWeight g.charge (g.weaken q) 1
  rw [Bridge.response,Bridge.response,hq.value,hq.value,XY.fourier_eq,XY.fourier_eq,
    XY.angleAverage,XY.angleAverage,XY.partition,XY.partition,
    ← Ring.Patch.integral_restrict ι (f.continuous.fun_mul hw),
    ← Ring.Patch.integral_restrict ι hw]
  simp only [h.angle hq]
  rfl

theorem Induced.run_map (h : Induced g G ι κ) (b a : V) (w : List V)
    (u : History V) (v : History W) (hq : Extension ι (u 0) (v 0)) :
    run g a w (terminal g b) u = run G (ι a) (w.map ι) (terminal G (ι b)) v := by
  induction w generalizing a u v with
  | nil =>
    rw [List.map_nil,Bridge.run_nil,Bridge.run_nil,terminal,terminal,hold,hold,hq.value]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ =>
      congrArg ENNReal.ofReal (h.vacuum (hq.update b t))
  | cons j w ih =>
    rw [List.map_cons,Bridge.run_cons,Bridge.run_cons,h.jump,hold,hold,hq.value]
    exact congrArg (_ * ·) (setLIntegral_congr_fun measurableSet_Ioo fun t _ =>
      ih j (record a u t) (record (ι a) v t) (hq.update a t))

omit [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W] in
theorem finish_map (ι : V ↪ W) (a : V) (w : List V) :
    finish (ι a) (w.map ι) = ι (finish a w) := by
  induction w generalizing a with
  | nil => rfl
  | cons j w ih => exact ih j

theorem Induced.ordinary_map (h : Induced g G ι κ) (hq : Extension ι q Q)
    (a b : V) (w : List V) :
    ordinary g q a b w = ordinary G Q (ι a) (ι b) (w.map ι) := by
  cases w with
  | nil => rfl
  | cons j w =>
    simp only [List.map_cons,ordinary,finish_map,ι.injective.eq_iff,h.vacuum hq,
      h.run_map b j w (initial q) (initial Q) hq]

/-- The marked visit on the smaller graph uses only actual words of
the larger graph, with exactly the same initial normalization. -/
theorem Induced.visit (h : Induced g G ι κ) (hq : Extension ι q Q)
    (a b : V) {A : V → Prop} {B : W → Prop} (he : ∀ i, A i → B (ι i)) :
    Arrival.visit g q a b A ≤ Arrival.visit G Q (ι a) (ι b) B := by
  unfold Arrival.visit Bridge.tested
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective
    (List.map_injective_iff.mpr ι.injective) _)
  refine tsum_le_tsum fun w => ?_
  rw [h.ordinary_map hq]
  refine mul_le_mul_left ?_ _
  unfold Arrival.mark
  split
  · rename_i hw
    obtain ⟨i,hi,ha⟩ := hw
    rw [ite_eq_left (show ∃ j ∈ w.map ι, B j from ⟨ι i,List.mem_map_of_mem hi,he i ha⟩)]
  exact zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Free
