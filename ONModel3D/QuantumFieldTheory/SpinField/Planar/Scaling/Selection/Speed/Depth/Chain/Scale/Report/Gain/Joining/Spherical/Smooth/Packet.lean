module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Gram

/-! The reflected and forward point packets stay separated throughout nonnegative time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply coordinateFieldMirror_reflect_isometry IsUnitBumpAt)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}
    (hr : RepresentsCompactMoments Q K)
    (hs : ∀ n c, ContinuousOn (K n c) {x | Function.Injective x})

structure Packet where
  n : ℕ
  c : Fin n → Fin 2
  x : Config 2 n
  inj : Function.Injective x
  pos : ∀ i, 0 < x i 0

def flip (x : Point 2) := (coordinateFieldMirror 0).reflect x

theorem flip_apply (x : Point 2) (i : Fin 3) :
    flip x i = if i = 0 then -x i else x i := coordinateFieldMirror_reflect_apply 0 i x

theorem flip_flip (x : Point 2) : flip (flip x) = x := by
  funext i
  by_cases hi : i = 0 <;> simp [flip_apply,hi]

theorem flip_add (x : Point 2) (t : ℝ) : flip (x+time t) + time t = flip x := by
  funext i
  by_cases hi : i = 0 <;> simp [flip_apply,time,hi]

theorem continuous_flip : Continuous flip := (coordinateFieldMirror_reflect_isometry 0).continuous

variable (u v : Packet)

def Packet.block (u : Packet) (m : ℕ) : Block :=
  ⟨u.n,u.c,Rotation.probes u.x m⟩

def axis (u v : Packet) (t : ℝ) : Config 2 (u.n+v.n) :=
  Fin.append (flip ∘ u.x) (fun i => v.x i + time t)

def read (K : Kernel 2) (u v : Packet) (t : ℝ) :=
  K (u.n+v.n) (Fin.append u.c v.c) (axis u v t)

theorem apart {t : ℝ} (ht : 0 ≤ t) : Function.Injective (axis u v t) := by
  refine Fin.append_injective_iff.mpr
    ⟨(coordinateFieldMirror_reflect_isometry 0).injective.comp u.inj,
      fun i j e => v.inj (add_right_cancel e),fun i j e => ?_⟩
  have hh := congrFun e 0
  rw [Function.comp_apply,flip_apply,ite_eq_left rfl,Pi.add_apply,time_at] at hh
  exact (neg_neg_of_pos (u.pos i)).not_ge ((add_pos_of_pos_of_nonneg (v.pos j) ht).le.trans_eq hh.symm)

include hs in
theorem read_continuous : ContinuousOn (read K u v) (Set.Ici 0) := by
  have h : Continuous (axis u v) := by
    refine continuous_pi fun i => ?_
    cases i using Fin.addCases with
    | left i =>
      simp only [axis,Fin.append_left]
      exact continuous_const
    | right i =>
      simp only [axis,Fin.append_right]
      exact continuous_const.add continuous_time
  exact (hs _ _).comp h.continuousOn fun t ht => apart u v ht

include hr hs in
theorem read_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m => entry Q (u.block m) (v.block m) t) atTop (𝓝 (read K u v t)) := by
  let f (m : ℕ) := Fin.append (mirror ∘ Rotation.probes u.x m) (later t ∘ Rotation.probes v.x m)
  refine bump hr hs (Fin.append u.c v.c) (apart u v ht) f fun m i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [axis,f,Fin.append_left]
    exact IsUnitBumpAt.reflect_of_isometry (coordinateFieldMirror_reflect_isometry 0)
      (Rotation.probes_bump u.x m i)
  | right i =>
    simp only [axis,f,Fin.append_right]
    exact (Rotation.probes_bump v.x m i).shift (time t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
