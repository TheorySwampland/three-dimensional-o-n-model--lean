module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sampled.Drive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Interface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Transport.Basis

/-! A moving comparison on the actual visits suffices for the
sequential test. The angular and axial conclusions use the same
pair, amplitude, scalar table and subsequence of visit times. -/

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

variable {r : Rates} {δ C₀ : ℝ}

variable {χ : Cutoff} {γ : ℝ}

def Response (s : Scene hν hS hp) (r : Rates) (z : ℕ → Sample) (i : ℕ) (t a : ℝ) :=
  s.diff r (z i).L (z i).R (z i).j t a / s.size (z i) ^ 2

def Outside (s : Scene hν hS hp) (E : s.Correction) (z : ℕ → Sample)
    (u : Ultrafilter ℕ) (r : Rates) : Prop :=
  ∀ j ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] j) →
    ∀ ε > 0, ∀ n : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ),
      Lattice.Tails u (frames s E z r) (windows s E z r) (Sample.size E ∘ z)
        (Prod.fst ∘ y) (Prod.snd ∘ y) ε n h

def Close (s : Scene hν hS hp) (r : Rates) :=
  ∀ {E : s.Correction} {z : ℕ → Sample} {u : Ultrafilter ℕ}, Visit s E z u →
    Lattice.Compared u (Response s r z) (frames s E z r) (windows s E z r) (Sample.size E ∘ z)

theorem fit (hd : δ ≤ 1) (hc : 1 ≤ C₀) (hr : s.Room r δ C₀)
    (hrep : ∀ {E : s.Correction} {z : ℕ → Sample} {u : Ultrafilter ℕ},
      Visit s E z u → ∀ q : Choice s E z u, Lattice.Represented (Motion.unitField q.pair q.d) q.d)
    (hout : ∀ {E : s.Correction} {z : ℕ → Sample} {u : Ultrafilter ℕ},
      Visit s E z u → Choice s E z u → Outside s E z u r)
    (hb : Close s r) (hβ : E.β = s.initial.A.β)
    (G : Identity E χ γ) (he : G.diff = s.diff r) :
    s.Test G := by
  intro z hz ht hv Q hQ hlim
  obtain ⟨u,_,hu,_⟩ := Selection.Network.Height.Transport.grids
  have v : Visit s E z u := ⟨hβ,hz,ht,hv,hu⟩
  obtain ⟨q⟩ := v.choose hQ hlim
  have hB := zero_lt_one.trans_le (hc.trans hr.factor)
  refine Strong.Lattice.step_limit hν v.family inter_subset_right
    (T := s.R.T) (fun t => (s.R.reading.axis t).symm) hz ht hv hu q.W G q.axial
    (P := q.pair) (d := q.d) (q.weak v hr) (q.differentiable v hr) q.symmetry
    (q.turn v hr) (fun _ hj _ _ x => q.move v hr _ hj.2 x _) (q.measured v hr)
    (hrep v q) (c := r.b) (f := r.b_f) hr.inner.1 hr.outer.1 hB ?_
  refine ⟨?_,fun j hj y hy => ⟨q.separated v hr hd j hj y hy,hout v q j hj y hy⟩⟩
  have hq : (fun i => G.quotient (z i)) = Response s r z := by
    funext i t a
    rw [Identity.quotient,he,Response,Final.Scene.size_eq hβ]
  rw [hq]
  exact hb v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled
end
