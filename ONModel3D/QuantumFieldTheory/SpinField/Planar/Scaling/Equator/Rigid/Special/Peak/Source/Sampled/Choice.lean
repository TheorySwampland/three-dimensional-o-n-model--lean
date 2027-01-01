module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sampled.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Carry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Construct the common magnetic grid and terminal axial
model on the sample times. The scalar law is then determined
at every separated pair by one chart computation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Peak Peak.Curvature Peak.Wall
open Final (Scene Rates series)
open Selection.Speed (spacing)
open Equator.Quiet.Profile.Primitive (Family)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {u : Ultrafilter ℕ} {z : ℕ → Sample} {E : s.Correction}

structure Choice (s : Scene hν hS hp) (E : s.Correction) (z : ℕ → Sample) (u : Ultrafilter ℕ) where
  G : Axis.Purity.Insert.Grid hν u (times z)
  primary : G.Q ∈ primaryLaws ν G.F G.p
  W : Width.Model u (terminal ∘ times z)
  A : Mixed.Table u ν (times z) (readings s E z)
  U : ℝ
  axial : AxialLaw u ν (terminal ∘ times z) (readings s E z) U
  law : Law G A U

theorem Visit.choose (v : Visit s E z u) {Q : FieldLaw 2} (hQ : Q ∈ s.F)
    (ht : Tendsto (fun i => series ν S p (z i).j) atTop (𝓝 Q)) :
    Nonempty (Choice s E z u) := by
  have hl : Tendsto ((law ν S (probeUnit ν S p) ∘ spacing) ∘ times z) atTop (𝓝 Q) := ht
  have ha : Vanishing (spacing ∘ times z) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp v.top
  have he (i : ℕ) : ((spacing ∘ times z) i).val = (Real.exp (times z i))⁻¹ := Real.exp_neg _
  let G : Axis.Purity.Insert.Grid hν u (times z) :=
    ⟨S,p,Q,spacing ∘ times z,hS,hp,ha,hl,he,v.top,v.large⟩
  have hP := s.primary hQ
  obtain ⟨W⟩ := Final.width hν hS hp v.top hP hl v.large
  obtain ⟨A⟩ := Mixed.visit_table hν Current.bounded_twist v.family inter_subset_right
    v.valid v.depth v.rate v.large
  obtain ⟨U,_,hU,_⟩ := visit_axial hν Current.bounded_twist v.family inter_subset_right
    (T := s.R.T) (fun t => (s.R.reading.axis t).symm) v.valid v.depth v.rate v.large W
  have hpos (i) : 0 < terminal (times z i) :=
    Nat.floor_pos.mpr (Real.one_le_exp (Nat.cast_nonneg _))
  exact ⟨⟨G,hP,W,A,U,hU,complete G hP hpos v.scalar A hU⟩⟩

namespace Choice

variable (q : Choice s E z u)

abbrev d := 3 - Equator.Law.dimension q.G.p q.G.Q
abbrev φ := Reference.profile q.A
abbrev pair := Optics.result q.A q.φ q.d

theorem range : q.d ∈ Icc (2:ℝ) 3 := dimension q.G q.primary

end Choice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled
end
