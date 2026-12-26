module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet.Window

/-! All retained labels gain simultaneously on every ordinary moment refinement, including those spanning two moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet

open Finset

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Mirror.Insert (Rule Probe)
open Source (Within Steep Cancels moved gain)

variable {ι α : Type} {R : Rule ι α}

variable {κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {D C : Finset κ} {hit : ι → Finset κ} {s : Finset ι}

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal}
  {M : Motion R} {F : (ι → α) → κ → SpinConfiguration N → ℝ}
  {G : κ → SpinConfiguration N → ℝ} {H : κ → ℝ} {q : ι → α → ℝ} {z : ι → α}

open Finish (moment active Pieces)

variable {W : Window ι κ α} [Zero α]

theorem Fits.apply (h : Fits M hit D W n F G H)
    (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n)
    (hz : z ∈ Fintype.piFinset R.nodes) (hq : ∀ i ∈ s, R.allows i (q i)) :
    |Insert.integral R.nodes q s z (fun y => moment ν.toMeasure (F y) D)| ≤
      (∏ k ∈ D, H k) * ∏ i ∈ s, R.gain i := by
  rw [h.placed.moment (fun z hz k hk => (h.shifted z hz k hk).1) hz]
  have he := separated_slabs (s := s) (t := D \ s.biUnion hit)
    (p := W.p z) (q := W.q z) (D := H) (Y := F z)
    (u := W.u) (v := W.v) (X := Sheet.joint G hit D)
    (C := fun i => ∏ k ∈ D ∩ hit i, H k) (r := M.radius) (k := M.order)
    (m := M.mass) (γ := fun i => M.kernel i (q i)) (g := M.gap)
    hr hn (fun i _ => h.clear.interval i) (fun i _ => h.joint i)
    (fun i _ => h.joint_bound i) (fun i hi => M.cancellation i _ (hq i hi))
    (fun i _ => h.clear.order i) (fun i _ => h.clear.size i) (fun i _ => h.clear.pos i)
    (fun i _ j _ => h.clear.disjoint i j)
    (fun k hk => h.shifted z hz k (mem_sdiff.1 hk).1)
    (fun k hk => h.bound z hz k (mem_sdiff.1 hk).1)
    (fun i hi k hk => h.clear.apart z hz i k (mem_sdiff.1 hk).1
      (fun he => (mem_sdiff.1 hk).2 (mem_biUnion.2 ⟨i,hi,he⟩)))
  refine he.trans_eq ?_
  simp only [← M.rate]
  rw [prod_mul_distrib, split_product (D := D) (s := s) H h.placed.disjoint]
  ring

theorem Fits.probe (h : Fits M hit D W n F G H)
    (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n) :
    Probe R univ (used hit D) (∏ k ∈ D, H k) (fun y => moment ν.toMeasure (F y) D) := by
  refine ⟨prod_nonneg fun k hk =>
    (abs_nonneg _).trans (h.bound' k hk ν.toMeasure.nonempty_of_neZero.some),
    fun i hi y x => h.placed.stable (i := i) ?_ y x,
    fun _ hz _ _ _ _ hq => h.apply hr hn hz hq⟩
  exact fun k hk hh => hi (mem_used.2 ⟨k,hh,hk⟩)

theorem Fits.result [DecidableEq α] {B : Finset (Finset κ)}
    (h : Fits M hit D W n F G H) (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n)
    (hz : z ∈ Fintype.piFinset R.nodes) (hi : Incidence R hit D)
    (hp : Pieces B) (hb : active B = D) :
    |∑ y ∈ Fintype.piFinset R.nodes, (∏ i, R.weight i (y i)) *
      ∏ C ∈ B, moment ν.toMeasure (F y) C| ≤ Insert.price R univ * ∏ k ∈ D, H k := by
  subst D
  rw [hp.prod]
  exact Insert.signed_product (X := fun C z => moment ν.toMeasure (F z) C)
    (H := fun C => ∏ k ∈ C, H k) hz (touch hi hp)
    fun _ hC => (h.subset (Finish.subset_active hC)).probe hr hn

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Sheet
end
