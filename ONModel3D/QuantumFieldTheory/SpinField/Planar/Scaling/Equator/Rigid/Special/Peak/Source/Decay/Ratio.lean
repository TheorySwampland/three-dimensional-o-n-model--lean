module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Shape

/-! Keep one full-source denominator while all the individual
masks are inserted in the numerator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open scoped Topology
open Critical Stress.Fixed
open Mixed (Symbol Table)
open Equator.Quiet.Profile.Insertion (Frame)

variable {m : ℕ} {δ M : ℝ} {F : ℕ → Frame}
    {X : ℕ → Observable} {z : ℕ → Fin m → Site} {y : Config 2 m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {g : ℕ → Point 2 → ℝ} {f : Point 2 → ℝ}
    {b : Fin m → ℝ} {a : Fin m → Mask}

variable (A : Table u ν (time F) X) (h : Setup u F ν X)
    (he : ∀ᶠ i in u, Applied M (g i)) (hg : tracks u g f)

include h he hg

theorem partition_limit :
    Tendsto (fun i => (F i).mass (g i)) u (𝓝 (partition A f)) ∧ 1 ≤ partition A f := by
  let φ : ℕ → Fin 0 → Site := fun _ => Fin.elim0
  have hz : Tendsto (centers F φ) u (𝓝 Fin.elim0) :=
    tendsto_pi_nhds.mpr fun i => Fin.elim0 i
  have hp : ∀ᶠ i in u, Truncated 1 M (centers F φ i) (g i) := by
    filter_upwards [he] with i hi
    rw [show centers F φ i = Fin.elim0 by funext j; exact Fin.elim0 j]
    exact hi.1
  have ht : Tendsto (fun i => (F i).mass (g i)) u (𝓝 (partition A f)) := by
    refine (physical A Fin.elim0 h hz hp hg).congr fun i => ?_
    simp [tilt,post,Stress.Fixed.Construction.Transfer.group,Frame.mass]
  refine ⟨ht,ge_of_tendsto ht ?_⟩
  filter_upwards [h.smooth,he] with i hi hi'
  exact Frame.mass_one (by rw [h.state]; exact h.free) hi hi'.compact.choose_spec.1.compact hi'.2

theorem ratio_limit (v : Fin m → Symbol) (hz : Tendsto (centers F z) u (𝓝 y))
    (ha : ∀ i, Shape (b i) (a i)) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hy : Pairwise fun i j => δ < dist (y i) (y j)) (hb : ∀ i, δ ≤ b i/2) :
    Tendsto (fun i => (F i).read (g i) (perforate (centers F z i) a (g i))
      (post (F i) (X i) v (z i))) u (𝓝 (normalized A v y f (perforate y a f))) := by
  obtain ⟨ht,hp⟩ := partition_limit A h he hg
  refine (physical A v h hz (δ := δ) (M := M) ?_ (updated hg hz ha)).div ht
    (zero_lt_one.trans_le hp).ne'
  have hv := tendsto_pi_nhds.mp hz
  have hl : ∀ᶠ i in u, Pairwise fun j k => δ ≤ dist (centers F z i j) (centers F z i k) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hjk : j = k
    · exact .of_forall fun _ hn => (hn hjk).elim
    exact (((hv j).dist (hv k)).eventually_const_le (hy hjk)).mono fun _ hi _ => hi
  exact (he.and hl).mono fun _ hi => truncated hi.1 ha hd hi.2 hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
