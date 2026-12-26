module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian.Bound

/-! Positive-side translations cannot reduce the mirror separation to zero. This gives a bound for each matrix element independent of the translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half

open Filter MeasureTheory QFTInfra.Foundation Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
   coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal)
open Critical.Rotation (MirrorState localSide)
open Critical.Vacuum (Gram gramForm)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l : ℕ}

variable {P : Frame}

theorem apart (w : Side P) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ j Y, 0 < P.mirror.level Y →
      t < dist (P.mirror.reflect (w.pos j)) Y := by
  apply eventually_all.mpr
  intro j
  let X := P.mirror.reflect (w.pos j)
  have hn : P.mirror.level X < 0 := (P.packet.level_reflect _).trans_lt (neg_lt_zero.mpr (w.positive j))
  obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp
    ((P.mirror.continuous_level.tendsto X) (gt_mem_nhds hn))
  filter_upwards [gt_mem_nhds hr] with t ht Y hy
  rw [dist_comm]
  exact lt_of_lt_of_le ht (le_of_not_gt fun h => hy.not_ge (le_of_lt (hm h)))

theorem clear (w u : Side P) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ a : Offset P, Clear (combine w (shift u a)) t := by
  filter_upwards [clear_small (P.mirror.reflect.injective.comp w.injective),clear_small u.injective,
    apart w] with t hl hr hc a
  change Clear (Fin.append (P.mirror.reflect ∘ w.pos) (fun i => u.pos i + a.val)) t
  intro i
  refine Fin.addCases (fun b => ?_) (fun b => ?_) i
  · intro j
    refine Fin.addCases (fun d => ?_) (fun d => ?_) j
    · intro he
      simp only [Fin.append_left]
      exact hl _ _ (fun e => he (congrArg (Fin.castAdd _) e))
    intro _
    simp only [Fin.append_right,Fin.append_left,Function.comp_apply]
    exact hc b _ ((shift u a).positive d)
  intro j
  refine Fin.addCases (fun d => ?_) (fun d => ?_) j
  · intro _
    simp only [Fin.append_right,Fin.append_left,Function.comp_apply]
    rw [dist_comm]
    exact hc d _ ((shift u a).positive b)
  intro he
  simp only [Fin.append_right,dist_add_right]
  exact hr _ _ (fun e => he (congrArg (Fin.natAdd _) e))

theorem bounded [f.NeBot] (h : Limit.Joint ν η f v) (w u : Side P) :
    ∃ B : ℝ, ∀ a : Offset P, ‖entry ν f v w (shift u a)‖ ≤ B := by
  obtain ⟨C,_,hc⟩ := h.regular
  obtain ⟨t,ht,ht',hu⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (((eventually_lt_nhds zero_lt_one).and (clear w u)).filter_mono nhdsWithin_le_nhds)).exists
  let B := C * (((Fintype.card (Fin (w.n+u.n)):ℝ)+1)/t)^(Long.Profile.gain η)
  refine ⟨scale (Fin.append w.label u.label) (Real.sqrt B) B,fun a => ?_⟩
  rw [entry,Complex.norm_real,Real.norm_eq_abs]
  exact Cartesian.upper_along h hc ht ht'.le _ _ (distinct w (shift u a)) (hu a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Half
end
