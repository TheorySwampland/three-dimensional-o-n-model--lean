module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Window

/-! A single measured displacement transports both the original table and the later analytic inverse. Keep the translation of the encoded sequence as well as its period relation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock

open Filter Asymptotics Meet Selection.Path Selection.Path.Series Network
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open Move Ordinary
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Motion (l : Filter ℕ) (w J : ℕ → ℝ) (k : ℕ)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (d : ℕ → X) (v : Family ℕ X X) : Prop where
  positive : PositiveScale l w
  common : Depth.Common l w J
  late : l ≤ atTop
  uniform : Depth.Uniform l w 4
  nonneg : ∀ n, 0 ≤ w n
  next : (fun t => w (t+1)) =O[l] w
  growth : Meet.Trajectory.Growth l (fun s => layer (R s))
  zero : ∀ s, R s 0 = 0
  follows : Recenter.Follows l w J R v
  speed : d =O[l] w
  bounded : BoundedCoeff l v
  base : ∀ s, origin (v s) = d s
  flat : Tendsto (fun s => origin (v s).derivSeries) l (𝓝 0)
  translates : Translates l w d v (fun s => v (s+1))
  shift : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (p : Family ℕ X Y) (n N b : ℕ),
    OnWindow l w k n N b (moved (lagCut w J (action R p)) v n)


variable {l : Filter ℕ} {w J : ℕ → ℝ} {k : ℕ}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))} {d : ℕ → X} {v : Family ℕ X X}
    (m : Motion l w J k R d v)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {p : Family ℕ X Y} {y : Y}

set_option maxHeartbeats 1500000

include m

theorem Motion.encoded (hk : k ≠ 0) (hp : BoundedCoeff l p)
    (ht : Translates l w d p (fun s => p (s+1))) :
    ∃ P, Encodes k (lagCut w J (action R p)) P ∧ BoundedCoeff l P ∧
      Translates l w d P (fun s => P (s+1)) ∧
      Modulo l w v P (Move.read (Fold.advance k) P) := by
  have hD := action_growth m.positive m.common m.growth hp
  have hn := Recenter.next m.positive m.common hD
  have hc := lagCut_finite w J (action R p)
  have hr := Recenter.centered m.positive m.common m.late m.uniform m.nonneg m.next m.growth
    m.zero m.follows m.speed m.bounded m.base m.flat m.translates hp ht hk
  obtain ⟨P,he,hb,hstep⟩ := Ordinary.periodic m.positive hk m.bounded m.base m.speed hc hD hn hr
    (m.shift p)
  obtain ⟨S,hs⟩ := encode (longBlock k) hc
  have hl := longBlock_ne hk
  have hS := hs.bounded hl (hD _ (lag_rate_pos hl))
  have hS' := hs.next.bounded hl (hn _ (lag_rate_pos hl))
  exact ⟨P,he,hb,he.translates hk
    (hs.all_centered m.positive hk (m.speed.trans_tendsto m.positive.zero) hS hS' hr),hstep⟩

theorem Motion.stencil (hk : k ≠ 0) (hp : BoundedCoeff l p)
    (ht : Translates l w d p (fun s => p (s+1)))
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 y)) (C : ℕ) :
    ∃ P, Encodes k (lagCut w J (action R p)) P ∧
      let H := Move.read (block k C) P
      BoundedCoeff l H ∧ Translates l w d H (fun s => H (s+1)) ∧
      Modulo l w v H (Move.read (diagonal C) p) ∧
      Tendsto (fun s => origin (H s)) l (𝓝 (diagonal C y)) := by
  obtain ⟨P,he,hb,hr,hm⟩ := m.encoded hk hp ht
  have h := block_modulo m.positive hk he hm C
  rw [lagCut_zero,action_zero] at h
  refine ⟨P,he,bounded_linear _ hb,translate_read _ hr,h,?_⟩
  have hz : Tendsto (fun s => origin (v s)) l (𝓝 0) := by
    rw [funext m.base]
    exact m.speed.trans_tendsto m.positive.zero
  have hl : Tendsto (fun s => origin (Move.read (diagonal C) p s)) l (𝓝 (diagonal C y)) :=
    ((diagonal C).continuous.tendsto _).comp ho
  have hh := (h.origin_limit (m.positive.pos.mono fun _ hs => hs.le) m.positive.zero hz).add hl
  simpa only [sub_add_cancel,zero_add] using! hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Clock
end
