module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Scale
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Choose fixed wall and pressure constants before the two clocks are compared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Source (quadratic quadratic_nonneg)
open Source.Motion (D D_pos Q_nonneg)
open Source.Lattice (scalePrice)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one)
variable {ν : Construction.Mesh.Grid.Law} {σ : ℝ}

open Price (Paid)
open Source.Representation
open Source.Expansion (Schedule actual corrected)
open Source.Cloud (Slice)
variable {C B δ γ : ℝ}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open Source.Insertion (point_bounded)
open Source.Expansion (counter counter_le)
variable {S : Scheme F.ν}

variable {m n p p' y₁ y₂ e j D₀ N Z A : ℝ}

open Stress.Fixed.Gap
open Equator.Quiet.Profile.Insertion (unit_cost expense)
variable {T : Scheme G.ν} {w' : Window} {a' q' M' l' s' : ℝ}

structure Supply (T : Scheme ν) (m K B C : ℝ) : Prop where
  schedule : Allow T m
  wall : Price.Rate K
  pressure : ∀ t : ℝ, m ≤ t → Single.Pressure.Finite ν ⌈exp t⌉₊ (T.B*B+4) 4 C
  positive : 0 ≤ C
  cost : ∀ t : ℝ, 0 ≤ t → ((exp t)^3)⁻¹/amp ν t * Report.unit ν ⌈exp t⌉₊ ≤ B
  price : Size m B
  ratio : Size m K
  charge : Size m C
  drive : Size m (T.slope*T.B)
  chart : Size m (Far.coefficient T.B T.slope T.data.K)

theorem supply (T : Scheme ν) : ∀ᶠ m in atTop, ∃ K B C, Supply T m K B C := by
  obtain ⟨K,hK⟩ := Price.rate
  obtain ⟨B,hB,hb⟩ := unit_cost T.data.P.free
  have ht := T.data.field
  obtain ⟨C,hC,hc⟩ := Single.Pressure.finite T.data.P.free
    (by positivity : 0 ≤ T.B*B+4) (by norm_num : (0:ℝ) ≤ 4)
  have he := (tendsto_nat_ceil_atTop.comp tendsto_exp_atTop).eventually hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  filter_upwards [allow T,Size.eventually B,Size.eventually K,Size.eventually C,
    Size.eventually (T.slope*T.B),Size.eventually (Far.coefficient T.B T.slope T.data.K),
    eventually_ge_atTop N] with m hm h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨K,B,C,hm,hK,fun t h => hN t (h₆.trans h),zero_le_one.trans hC,?_,
    h₁,h₂,h₃,h₄,h₅⟩
  intro t ht
  simpa only [one_mul,expense,one_rpow,mul_one] using
    hb t 1 ⟨one_pos,le_rfl⟩ (by rw [one_mul]; exact one_le_exp ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
