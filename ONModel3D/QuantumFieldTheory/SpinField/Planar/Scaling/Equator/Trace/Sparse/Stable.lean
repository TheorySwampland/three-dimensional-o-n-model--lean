module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Point
import Mathlib.Tactic.Linarith

/-! # Sparse heat readings modulo independent solenoidal corrections -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

variable {T : ℕ → Stencil} {R : ℕ → ℕ} {F : ℕ → Observable}
    {e : Experiment ν} {C ε : ℝ}

/-- Use either the full spatial ray or the length-weighted entry
before spatial averaging. -/
def Source (T : ℕ → Stencil) (R : ℕ → ℕ) (F : ℕ → Observable) : Prop :=
  ∀ d, 0 < d → F d = divergence (sample T R d) ∨ F d = divergence (field T R d)

theorem Source.ray (T : ℕ → Stencil) (R : ℕ → ℕ) :
    Source T R (fun d => divergence (sample T R d)) := fun _ _ => Or.inl rfl

theorem Source.entry (T : ℕ → Stencil) (R : ℕ → ℕ) :
    Source T R (fun d => divergence (field T R d)) := fun _ _ => Or.inr rfl

theorem Source.bound (h : Source T R F) (hν : IsFreeBoundaryState betaChi ν)
    (hd : 0 < d) {U : Column} (hu : Ready U) (hl : Lift ν d (F d - divergence U) ε) :
    Mirror.reading (mirrors T R ν) (index d) ≤ 216 * expense ν d U + 216 * ε := by
  obtain ⟨V,hv,hV,h₀⟩ := hl
  have he : divergence (U+V) = F d := by rw [divergence_add,hV,add_comm,sub_add_cancel]
  have hm : Mirror.reading (mirrors T R ν) (index d) ≤ 108 * expense ν d (U+V) := by
    rcases h d hd with hr|hr
    · exact column_le hν _ _ hd (hu.add hv) (hr.symm.trans he.symm)
    exact weighted_bound hν _ _ hd (hu.add hv) (hr.symm.trans he.symm)
  linarith only [hm,h₀,expense_add hν hu hv hd]

theorem Stable.readings (hs : Stable ν F) (hν : IsFreeBoundaryState betaChi ν)
    (h : Source T R F) (hc : ∀ᶠ d in atTop, Lift ν d (F d) C) (L : ℕ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∑ i ∈ Finset.range L, Mirror.reading (mirrors T R ν)
        (Trace.multiple (index (2^i)) n)) ≤ 864 * C + L * (216 * ε) := by
  have hu : ∀ᶠ d in atTop, ∀ i ∈ Finset.range L,
      Lift ν (2^i*d) (F (2^i*d) - F d) ε :=
    (eventually_all_finset _).mpr fun i _ => hs.multiple hν i hε
  refine (tendsto_add_atTop_nat 1).eventually (hc.and hu) |>.mono ?_
  rintro n ⟨h₀,h₁⟩
  obtain ⟨U,hU,hup,he⟩ := h₀
  have h₂ (i : ℕ) (hi : i ∈ Finset.range L) :
      Mirror.reading (mirrors T R ν) (Trace.multiple (index (2^i)) n) ≤
        216 * expense ν (2^i*(n+1)) U + 216 * ε := by
    rw [index_multiple _ (by positivity)]
    apply h.bound hν (by positivity) hU
    rw [hup]
    exact h₁ i hi
  refine (Finset.sum_le_sum h₂).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linarith only [fixed_sum hν hU L n,he]

theorem Stable.sparse (hs : Stable ν F) (hν : IsFreeBoundaryState betaChi ν)
    (he : e.mirror = mirrors T R ν) (h : Source T R F)
    (hc : ∀ᶠ d in atTop, Lift ν d (F d) C) : (e.trial hν).Sparse := by
  intro ε hε
  obtain ⟨L,hL⟩ := exists_nat_gt (1728 * C / ε)
  have hh : 1728*C < L * ε := (div_lt_iff₀ hε).mp hL
  refine ⟨(Finset.range L).image (fun i => index (2^i)),?_⟩
  filter_upwards [hs.readings hν h hc L (show 0 < ε/432 by positivity)] with n hn
  by_contra! hbad
  have ht := Finset.sum_le_sum (s := Finset.range L)
    (fun i hi => hbad (index (2^i)) (Finset.mem_image_of_mem _ hi))
  simp only [Experiment.heat,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ht
  linarith only [hh,ht.trans hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
