module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Source.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Price.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Sum.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Hold the exterior exponent, terminal constant and onset of the
prediction regime fixed while selecting a source and a mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

variable {S : Shell F.ν A G} {q p D l U X α e : ℝ} {ω' : Point 2 → ℝ}
open Scale (signal)

variable {R T N n P Z J E V : ℝ}

variable {C φ η : ℝ} {mode : Endpoint.Mode}
open Source.Distant (proximity)
open Scale (thin)

structure Setup (ν : Construction.Mesh.Grid.Law) {A : ℝ} {G : Primitive.Control}
    (S : Shell ν A G) (b U K D δ φ N V T Z C : ℝ) : Prop where
  small : δ ∈ Ioc (0:ℝ) (1/1000)
  exponent : 1+100*δ ≤ φ
  limit : φ ≤ 9/8
  estimate : Source.Tail.Outer.Estimate ν φ V N
  floor : 1 ≤ N
  large : 10^10 ≤ T
  onset : ∀ r ≥ T, G.cost*10^33 ≤ r^δ
  threshold : Threshold Z K D N T G
  budget : Fee.Budget S b U (price K+1) δ T V C

theorem Setup.kernels (S : Shell ν A G)
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ ∈ Ioc (0:ℝ) (1/1000), ∃ φ N V T : ℝ, ∀ b U K D : ℝ,
      ∃ Z C, Setup ν S b U K D δ φ N V T Z C := by
  obtain ⟨φ,hφ,V,hV,N,hN,he⟩ := Source.Tail.outer hν
  let δ := min (1/1000) ((φ-1)/100)
  have hδ : δ ∈ Ioc (0:ℝ) (1/1000) :=
    ⟨lt_min (by norm_num) (div_pos (sub_pos.mpr hφ.1) (by norm_num)),min_le_left ..⟩
  have hg : 1+100*δ ≤ φ := by
    linarith only [show δ ≤ (φ-1)/100 from min_le_right ..]
  obtain ⟨T,ht⟩ := Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop (10^10:ℝ)).and
    ((tendsto_rpow_atTop hδ.1).eventually_ge_atTop (G.cost*10^33)))
  refine ⟨δ,hδ,φ,N,V,T,fun b U K D => ?_⟩
  obtain ⟨Z,hZ⟩ := Moment.Field.threshold K D N T G
  exact ⟨Z,_,⟨hδ,hg,hφ.2,he,hV.trans hN,(ht T le_rfl).1,fun r hr => (ht r hr).2,
    hZ,Fee.budget S b U (price K+1) δ T V⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
