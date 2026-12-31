module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Physical

/-! Divide every punctured reading by the same full-source
partition function. The latter is bounded below by one before
taking the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology
open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame)
open Peak.Wall (terminal)

structure Setup (u : Ultrafilter ℕ) (F : ℕ → Frame)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : ℕ → Observable) : Prop where
  large : (u : Filter ℕ) ≤ atTop
  free : IsFreeBoundaryState betaChi ν
  state : ∀ i, (F i).ν = ν
  top : Tendsto (time F) u atTop
  smooth : ∀ᶠ i in u, 0 < (F i).ρ
  limit : Tendsto (fun i => (F i).ρ) u (𝓝 0)
  price : PowerPrice u (terminal ∘ time F) X 3

def Background (R M : ℝ) (f : Point 2 → ℝ) : Prop :=
  Holes 1 R M (Fin.elim0 : Config 2 0) f ∧ 0 ≤ f

variable {m : ℕ} {δ R M : ℝ} {F : ℕ → Frame}
    {X : ℕ → Observable} {z : ℕ → Fin m → Site} {y : Config 2 m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {g j : ℕ → Point 2 → ℝ} {f k : Point 2 → ℝ}

def partition {t : ℕ → ℝ} (A : Table u ν t X) (f : Point 2 → ℝ) :=
  value A (Fin.elim0 : Fin 0 → Symbol) Fin.elim0 f

def normalized {t : ℕ → ℝ} (A : Table u ν t X) (v : Fin m → Symbol)
    (y : Config 2 m) (f k : Point 2 → ℝ) :=
  value A v y k / partition A f

variable (A : Table u ν (time F) X) (h : Setup u F ν X)
    (he : ∀ᶠ i in u, Background R M (g i)) (hg : tracks u g f)

include h he hg

theorem partition_limit :
    Tendsto (fun i => (F i).mass (g i)) u (𝓝 (partition A f)) ∧ 1 ≤ partition A f := by
  let φ : ℕ → Fin 0 → Site := fun _ => Fin.elim0
  have hz : Tendsto (centers F φ) u (𝓝 Fin.elim0) :=
    tendsto_pi_nhds.mpr fun i => Fin.elim0 i
  have hp : ∀ᶠ i in u, Holes 1 R M (centers F φ i) (g i) := by
    filter_upwards [he] with i hi
    rw [show centers F φ i = Fin.elim0 by funext j; exact Fin.elim0 j]
    exact hi.1
  have ht : Tendsto (fun i => (F i).mass (g i)) u (𝓝 (partition A f)) := by
    refine (physical A Fin.elim0 h.large h.free h.state h.top h.smooth h.limit
      h.price hz hp hg).congr fun i => ?_
    simp [tilt, post, Stress.Fixed.Construction.Transfer.group, Frame.mass]
  refine ⟨ht,ge_of_tendsto ht ?_⟩
  filter_upwards [h.smooth, he] with i hi hi'
  exact Frame.mass_one (by rw [h.state]; exact h.free) hi hi'.1.compact hi'.2

theorem normalized_limit (v : Fin m → Symbol) (hz : Tendsto (centers F z) u (𝓝 y))
    (hj : ∀ᶠ i in u, Holes δ R M (centers F z i) (j i)) (hk : tracks u j k) :
    Tendsto (fun i => (F i).read (g i) (j i) (post (F i) (X i) v (z i))) u
      (𝓝 (normalized A v y f k)) := by
  obtain ⟨ht,hp⟩ := partition_limit A h he hg
  exact (physical A v h.large h.free h.state h.top h.smooth h.limit h.price hz hj hk).div
    ht (zero_lt_one.trans_le hp).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
