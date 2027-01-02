module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Raw

/-! The support power of the initial pressure is available at every stopped height. The constant is allowed to depend on the given finite support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed source allowance)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Euclidean.Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


open Finset Metric Turn.Draw.Local
open Acceleration.Scalar (Hull)
open Acceleration.Register (Packet)
open Shield.Final.Frozen (Row line)
open Translation.Packet (labels packets mem_packets)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable (Y : Panel X₀ z g o hp curve M P D)
    (Z : Stack.Window (Start.Transfer.RealArc.sample X₀.F X₀.o η curve))
    (c : Inputs o) (W : Finset Site) (N : ℕ)
    {V : Finset (Finset Site)} {U : ℕ → Finset Site} {ρ ε : ℝ}


open Translation.Packet (weight)
open Register (size)
open Real (exp)

theorem charged_bound (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hρ : 0 < ρ) (hs : ρ < Y.disk) {X : Finset Site} (hx : X.Nonempty)
    {t : ℂ} (ht : t ∈ ball (0:ℂ) Z.radius) (hr : ‖t‖ ≤ ρ) :
    ‖charged Y Z c W N t X‖ ≤
      Stack.overhead X₀.F r η X * Z.bound *
        raw H (16*Y.costBound) (2*((q^2)⁻¹/ρ)) 1 X * ‖t‖^X.card := by
  have hX := split_packet g.geometry.positive.le X
  have hf : 0 ≤ Stack.overhead X₀.F r η X :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have hh := Z.bounded t ht
  rw [charged,Stack.table,ite_eq_right hx.ne_empty]
  refine (Stack.output_bound g η hX q _ _).trans ?_
  rw [support_split,mul_assoc _ (raw ..)]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hh hf) ?_
    (prod_nonneg fun _ _ => mul_nonneg zero_le_two (norm_nonneg _))
    (mul_nonneg hf ((norm_nonneg _).trans hh))
  have he : ∑ V ∈ split H X, V.card = X.card := by
    change size _ = _
    rw [← hX.support_card,support_split]
  rw [raw,← he,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => mul_nonneg zero_le_two (norm_nonneg _)) fun V hV => ?_
  have h₁ := Shield.Order.actual Y c W N h₀ ha hρ hs 0 (Nat.zero_le N)
    (hX.connected V hV).1 hr
  rw [Translation.Packet.weight,norm_mul,norm_pow] at h₁
  exact (mul_le_mul_of_nonneg_right
    (le_self_pow₀ one_le_two (by omega : 0+1+V.card ≠ 0)) (norm_nonneg _)).trans h₁

theorem charged_power (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    {X : Finset Site} (hx : X.Nonempty) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝 0, ‖charged Y Z c W N t X‖ ≤ K*‖t‖^X.card := by
  obtain ⟨ρ,hρ,hs⟩ := exists_between Y.branch.positive
  refine ⟨Stack.overhead X₀.F r η X * Z.bound * raw H (16*Y.costBound)
    (2*((q^2)⁻¹/ρ)) 1 X,?_⟩
  filter_upwards [ball_mem_nhds (0:ℝ) (lt_min Z.positive hρ)] with t ht
  obtain ⟨hz,hr⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp ht)
  rw [← Complex.norm_real]
  exact charged_bound Y Z c W N h₀ ha hρ hs hx (mem_ball_zero_iff.mpr
    (by rw [Complex.norm_real]; exact hz)) (by rw [Complex.norm_real]; exact hr.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Ordinary
end
