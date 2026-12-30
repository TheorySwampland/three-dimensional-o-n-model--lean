module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Volume

/-! A finite sensor with a reconstruction of the ideal projection
table. Only the independent public variable and the decoder are
needed to transfer the estimates. The loss is tested in every
ambient free volume of the tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Recovery.Letter.Channel (Decoder)
open Recovery.Letter.Piece (Heights Row Vector read table continuous_read continuous_table)
open Recovery.Layer.Match.Stair (Region)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {c : Site} {L q r : ℕ} {ν : ProbabilityMeasure Ω} {m δ ε : ℝ}

structure Copy (ν : ProbabilityMeasure Ω) (q r : ℕ) (m δ : ℝ) (P : Sensor A c L) where
  E : Type
  [space : MeasurableSpace E]
  π : Measure E
  [prob : IsProbabilityMeasure π]
  height : E → Heights q
  uniform : MeasurePreserving height π volume
  decoder : Site → Decoder A (E × Vector q r) (π.prod volume)
  bound : ∀ {μ : ProbabilityMeasure Ω} {i : Site}, Region μ c L i →
    (∫ σ, loss (decoder i) (P.read σ i) (fun e => table q r m (read ν c L q r i σ) (height e))
      ∂μ.toMeasure) ≤ δ

attribute [instance] Copy.space Copy.prob

variable {P : Sensor A c L} (D : Copy ν q r m δ P)

def Copy.rows (i : Site) (σ : Ω) (e : D.E) : Vector q r :=
  table q r m (read ν c L q r i σ) (D.height e)

theorem Copy.joint (i : Site) : Measurable (Function.uncurry (D.rows i)) :=
  (continuous_table q r m).measurable.comp
    (((continuous_read ν c L q r i).measurable.comp measurable_fst).prodMk
      (D.uniform.measurable.comp measurable_snd))

theorem Copy.measurable (i : Site) (σ : Ω) : Measurable (D.rows i σ) :=
  (D.joint i).comp measurable_prodMk_left

variable [MeasurableSingletonClass A]

theorem Copy.integrable (i : Site) (μ : ProbabilityMeasure Ω) :
    Integrable (fun σ => loss (D.decoder i) (P.read σ i) (D.rows i σ)) μ.toMeasure :=
  loss_integrable _ P i (D.joint i) _

def Copy.mono (h : δ ≤ ε) : Copy ν q r m ε P :=
  { D with bound := fun hμ => (D.bound hμ).trans h }

def Copy.change {Q : Sensor A c L}
    (h : ∀ {μ : ProbabilityMeasure Ω} {i : Site}, Region μ c L i →
      (∫ σ, Q.distance P i σ ∂μ.toMeasure) ≤ ε) : Copy ν q r m (δ+ε) Q where
  E := D.E
  π := D.π
  height := D.height
  uniform := D.uniform
  decoder := D.decoder
  bound := by
    intro μ i hμ
    have hi := D.integrable i μ
    have hj := (Q.distance_test P i).integrable μ.toMeasure
    refine (integral_mono_of_nonneg (.of_forall fun _ => loss_nonneg ..) (hi.add hj)
      (.of_forall fun σ => loss_change _ _ _ (D.measurable i σ))).trans ?_
    rw [integral_add' hi hj]
    exact add_le_add (D.bound hμ) (h hμ)

theorem read_moment (hν : IsFreeBoundaryState betaChi ν) {μ : ProbabilityMeasure Ω}
    {i : Site} (hμ : Region μ c L i) (q r : ℕ) :
    (∫ σ, ‖read ν c L q r i σ‖ ∂μ.toMeasure) ≤ Fintype.card (Row q r × Fin 2) := by
  let F := read ν c L q r i
  have hc : Continuous F := continuous_read ν c L q r i
  have hi (k : Row q r × Fin 2) (_ : k ∈ Finset.univ) :
      Integrable (fun σ => |F σ k|) μ.toMeasure :=
    ((continuous_apply k).comp hc).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs (σ : Ω) : ‖F σ‖ ≤ ∑ k, |F σ k| := by
    simpa only [sub_zero,Pi.zero_apply,zero_sub,abs_neg] using
      Recovery.Layer.Match.Draw.norm_sub_le_sum (0 : Vector q r) (F σ)
  refine (integral_mono (hc.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_finsetSum _ hi) hs).trans ?_
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_card_nsmul _ _ (1:ℝ) (fun k _ => ?_)).trans_eq (by simp)
  let s := Recovery.Letter.Piece.cell c L i k.1
  let w := fun _ : Site => Recovery.Letter.Piece.coefficient ν L s
  have ht : s ⊆ Mesh.Root.Block.tile c L i := Recovery.Letter.Piece.subset_tile
  have hh := Recovery.Layer.Match.moment hν (hμ.inside.mono ht) w k.2 1
  norm_num only [Nat.factorial_one,Nat.cast_one,one_mul,mul_one,pow_one] at hh
  have hb := (integral_abs_sq_le _ (Signal.continuous_field s w k.2)).trans
    (hh.trans (Recovery.Letter.Piece.variance_le hν ht))
  exact le_trans (le_abs_self _) ((sq_le_sq.mp (hb.trans_eq (one_pow 2).symm)).trans_eq abs_one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw
end
