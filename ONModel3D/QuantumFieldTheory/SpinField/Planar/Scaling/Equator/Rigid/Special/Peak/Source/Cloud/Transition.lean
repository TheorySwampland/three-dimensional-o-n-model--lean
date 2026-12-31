module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Discrete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Mesh

/-! Change between the exponential lattice mesh and the integer
mesh of the analytic readings. The fixed holes may move. The
conclusion is a joint limit off the collision planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Peak.Wall (terminal tendsto_terminal)
open Mixed (Symbol slot Table)
open Source.Lattice (siteAt)
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame)

variable {m n : ℕ} {δ R M B C D β : ℝ} {F : ℕ → Frame}
    {X : ℕ → Observable} {z : ℕ → Fin m → Site} {y : Config 2 m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {g : ℕ → Point 2 → ℝ} {f : Point 2 → ℝ}

theorem locations_limit (ht : Tendsto (time F) u atTop)
    (hz : Tendsto (centers F z) u (𝓝 y)) {x : ℕ → Config 2 n} {p : Config 2 n}
    (hx : Tendsto x u (𝓝 p)) :
    Tendsto (fun i => Stress.position (mesh (terminal (time F i))) ∘
      locations (F i) (z i) (x i)) u (𝓝 (Fin.append y p)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  unfold locations
  refine Fin.addCases ?_ ?_ j
  · intro k
    simp only [Function.comp_apply, Fin.append_left]
    exact to_integer ht (w := fun i => z i k) (tendsto_pi_nhds.mp hz k)
  intro k
  simp only [Function.comp_apply, Fin.append_right]
  exact to_integer ht (w := fun i => siteAt (F i) (x i k))
    (Lattice.position_limit ht (tendsto_pi_nhds.mp hx k))

def tracks (u : Ultrafilter ℕ) (g : ℕ → Point 2 → ℝ) (f : Point 2 → ℝ) :=
  ∀ y : Point 2, ∀ x : ℕ → Point 2, Tendsto x u (𝓝 y) → Tendsto (fun i => g i (x i)) u (𝓝 (f y))

variable (A : Table u ν (time F) X) (v : Fin m → Symbol)
    (hF : ∀ i, (F i).ν = ν) (ht : Tendsto (time F) u atTop)
    (hz : Tendsto (centers F z) u (𝓝 y))

include hF ht hz

theorem word_limit {x : ℕ → Config 2 n} {p : Config 2 n}
    (hp : p ∈ clear y n) (hx : Tendsto x u (𝓝 p)) :
    Tendsto (fun i => word (F i) (X i) v (z i) (x i)) u (𝓝 (external A v y p)) := by
  have he := (A.read (labels v n)).moving (x := fun i => locations (F i) (z i) (x i)) hp
    (locations_limit ht hz hx)
  refine he.congr fun i => ?_
  rw [word, readings, hF]
  rfl

theorem joint (hg : tracks u g f) (n : ℕ) :
    Lattice.Varying u (clear y n) (fun i => discrete (F i) (X i) v (z i) (g i))
      (packet A v y f) := by
  intro p hp x hx
  have hx' := hx.mono_right nhdsWithin_le_nhds
  refine (word_limit A v hF ht hz hp hx').mul ?_
  exact tendsto_finsetProd _ fun k _ => hg _ _ (tendsto_pi_nhds.mp hx' k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
