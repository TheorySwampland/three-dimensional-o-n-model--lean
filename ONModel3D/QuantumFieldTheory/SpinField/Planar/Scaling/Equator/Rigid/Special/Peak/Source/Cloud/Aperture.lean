module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Normalized
import Mathlib.Tactic.Linarith

/-! Cut a separate smooth hole at each fixed leg. On every
separated chart the common radius for the collision bound can be
chosen before taking the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology
open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_smooth cut_mem)

variable {m : ℕ} {δ R M : ℝ} {F : ℕ → Frame}
    {X : ℕ → Observable} {z : ℕ → Fin m → Site} {y : Config 2 m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {g : ℕ → Point 2 → ℝ} {f : Point 2 → ℝ} {b : Fin m → ℝ}

def puncture (y : Config 2 m) (b : Fin m → ℝ) (f : Point 2 → ℝ) (x : Point 2) :=
  f x * ∏ i, (1 - cut (b i) (x-y i))

theorem puncture_le (y : Config 2 m) (b : Fin m → ℝ) (f : Point 2 → ℝ) (x : Point 2) :
    |puncture y b f x| ≤ |f x| := by
  rw [puncture, abs_mul, Finset.abs_prod]
  apply mul_le_of_le_one_right (abs_nonneg _)
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  have hi := cut_mem (b i) (x-y i)
  rw [abs_le]
  constructor <;> linarith only [hi.1,hi.2]

theorem puncture_holes (hf : Background R M f) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hz : Pairwise fun i j => δ ≤ dist (y i) (y j)) (hb : ∀ i, δ ≤ b i) :
    Holes δ R M y (puncture y b f) := by
  refine ⟨hd,hf.1.positive,hz,?_,?_,?_,fun x => (puncture_le ..).trans (hf.1.bound x)⟩
  · intro i x hx
    by_contra! h
    rw [dist_comm,dist_eq_norm] at h
    have he := cut_one (hd.1.trans_le (hb i)) (h.le.trans (hb i))
    exact hx (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
      (sub_eq_zero.mpr he.symm)))
  · intro x hx
    exact hf.1.support x (left_ne_zero_of_mul hx)
  refine hf.1.measurable.mul (Finset.measurable_prod _ fun i _ => ?_)
  exact (continuous_const.sub ((cut_smooth _).continuous.comp
    (continuous_id.sub continuous_const))).measurable

theorem tracks.puncture {w : ℕ → Config 2 m} (h : tracks u g f)
    (hw : Tendsto w u (𝓝 y)) (b : Fin m → ℝ) :
    tracks u (fun i => Cloud.puncture (w i) b (g i)) (Cloud.puncture y b f) := by
  intro x v hv
  refine (h _ _ hv).mul (tendsto_finsetProd _ fun i _ => ?_)
  exact (((cut_smooth (b i)).continuous.tendsto _).comp
    (hv.sub (tendsto_pi_nhds.mp hw i))).const_sub 1

theorem puncture_limit (A : Table u ν (time F) X) (h : Setup u F ν X)
    (he : ∀ᶠ i in u, Background R M (g i)) (hg : tracks u g f)
    (v : Fin m → Symbol) (hz : Tendsto (centers F z) u (𝓝 y))
    (hd : δ ∈ Ioc (0:ℝ) 1)
    (hy : Pairwise fun i j => δ < dist (y i) (y j)) (hb : ∀ i, δ ≤ b i) :
    Tendsto (fun i => (F i).read (g i) (puncture (centers F z i) b (g i))
      (post (F i) (X i) v (z i))) u (𝓝 (normalized A v y f (puncture y b f))) := by
  refine normalized_limit A h he hg v hz (δ := δ) ?_ (hg.puncture hz b)
  have ht := tendsto_pi_nhds.mp hz
  have hl : ∀ᶠ i in u, Pairwise fun j k => δ ≤ dist (centers F z i j) (centers F z i k) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases hjk : j = k
    · exact .of_forall fun _ hn => (hn hjk).elim
    exact (((ht j).dist (ht k)).eventually_const_le (hy hjk)).mono fun _ hi _ => hi
  exact (he.and hl).mono fun _ hi => puncture_holes hi.1 hd hi.2 hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
