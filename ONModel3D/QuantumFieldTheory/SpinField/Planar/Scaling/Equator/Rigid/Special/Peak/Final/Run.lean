module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Physical

/-! Fix the Gaussian trajectory, the template in direction two,
the reverse moment and the speed bound on a single physical
table. No peak or subsequence has been chosen at this stage. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete (signal vector)
open Peak.Wall (Template Table)
open Peak.Curvature (Signal)
open Speed (spacing)
open Mesh

structure Calibration where
  k : ℕ
  hk : 4 ≤ (k:ℝ)
  D : ℝ
  α : ℝ
  κ : ℝ
  A : ℝ
  ξ : ℝ
  depth : 0 < D
  params : Parameters α κ
  fast : 1 < A
  small : κ*A*3 < 1

set_option maxHeartbeats 900000 in
structure Bounds (ν : Grid.Law) extends Calibration where
  γ : ℝ
  c : ℝ
  H : ℝ
  a : ℝ
  P : ℕ → ℝ
  root : Discrete.Change.VaryRoot ν (Grid.gaussian ν k hk D) α κ A 2040 γ c H 37
  uniform : Discrete.Change.Uniform ν (Grid.gaussian ν k hk D) A 2040 γ c H 37
  rotation : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N
  planes : Root.Nets.Planes ν α
  gain : 0 < a
  cost : ∀ m, 1 ≤ P m
  all : ∀ m, Discrete.Change.Rigid.More.Uniform m ν (Grid.Window.standard k hk) k D a (P m)

set_option maxHeartbeats 900000 in
structure Conditions (ν : Grid.Law) extends Bounds ν where
  ρ : ℝ
  c₀ : ℝ
  C₀ : ℝ
  cpos : 0 < c₀
  Cpos : 0 < C₀
  reverse : 1 < A*ρ
  moment : ReverseMoment ν ρ c₀ C₀
  window : Discrete.Common.TensorWindow (trajectory ν k hk D α κ A) ξ

set_option maxHeartbeats 900000 in
structure Monitor (ν : Grid.Law) (S : LatticeFamily) (p : RealTest)
    (V : ℝ → Discrete.Raw) (α κ ξ : ℝ) where
  T : Peak.Wall.Template (signal V)
  K : ℝ
  axis : ∀ u, T.X u = vector (spacing u) (V u) 2
  t₀ : ℝ
  table : Peak.Wall.Table V T α κ ξ t₀ K
  station : Peak.Curvature.Signal (law ν S (probeUnit ν S p) ∘ spacing) (primaryLaws ν S p)
    (signal V) t₀ K
  η : ℝ
  positive : 0 < η
  speed : ∀ r : ℝ, 0 ≤ r → r < η → ∀ β : ℝ, β < ξ → ∀ i : Separate.Test,
    Speed.Bound (Speed.exponential (signal V) t₀ r) β
      (measurement ν S p i ∘ spacing)

structure Run (ν : Grid.Law) (S : LatticeFamily) (p : RealTest) extends Conditions ν where
  reading : Monitor ν S p (trajectory ν k hk D α κ A) α κ ξ

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}

set_option maxHeartbeats 900000 in
theorem run (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    Nonempty (Run ν S p) := by
  obtain ⟨k,hk,D,α,κ,A,ξ,hD,hκ,hA,hsize,_,_,⟨γ,c,H,a,P,hr,hu,hc,hn,ha,hP,hall⟩,
    ⟨ρ,c₀,C₀,_,hc₀,hC₀,hρ,hv⟩,hwin,hs⟩ := Pair.Physical.primary_with_transfer hν
  obtain ⟨T,K,hj,_,hw⟩ := hs 2
  obtain ⟨η,hη,ht⟩ := hw hS hp
  obtain ⟨t₀,hT,hS',hspeed,_⟩ := ht.exists
  let m : Calibration := ⟨k,hk,D,α,κ,A,ξ,hD,hκ,hA,hsize⟩
  let n : Bounds ν := ⟨m,γ,c,H,a,P,hr,hu,hc,hn,ha,hP,hall⟩
  let o : Conditions ν := ⟨n,ρ,c₀,C₀,hc₀,hC₀,hρ,hv,hwin⟩
  exact ⟨⟨o,⟨T,K,hj,t₀,hT,hS',η,hη,hspeed⟩⟩⟩

abbrev Run.V (R : Run ν S p) := trajectory ν R.k R.hk R.D R.α R.κ R.A

abbrev Run.T (R : Run ν S p) := R.reading.T
abbrev Run.K (R : Run ν S p) := R.reading.K
abbrev Run.t₀ (R : Run ν S p) := R.reading.t₀
abbrev Run.η (R : Run ν S p) := R.reading.η

abbrev series (ν : Grid.Law) (S : LatticeFamily) (p : RealTest) :=
  law ν S (probeUnit ν S p) ∘ spacing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
