module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Decay
import Mathlib.Data.Nat.Find

/-! A single ultrafilter suffices for the worst polar readings and the
worst almost closed readings. A diagonal choice forces the prescribed
curl tolerance to zero along that same ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter NonGaussian Stress.Fixed Stress.Fixed.Construction.Mesh
open scoped Topology

variable {ν : Grid.Law} {u : Ultrafilter ℕ} {s : ℕ → ℝ}
    {A B δ a : ℝ}

theorem uniform_polar
    (h : ∀ V : ℕ → Fin 3 → Observable, (∀ᶠ i in u, Trial ν (s i) (V i)) →
      ∀ᶠ i in u, m (B*s i) (V i) ≤ a) :
    ∀ᶠ i in u, ∀ V, Trial ν (s i) V → m (B*s i) V ≤ a := by
  by_contra hf
  have hn := Ultrafilter.eventually_not.mpr hf
  push Not at hn
  obtain ⟨V,hV⟩ := choice_eventually hn
  obtain ⟨i,hi,hb⟩ := (hV.and (h V (hV.mono fun _ hi => hi.1))).exists
  exact hi.2.not_ge hb

theorem uniform_curl (hu : (u : Filter ℕ) ≤ atTop)
    (h : ∀ (V : ℕ → Fin 3 → Observable) (e : ℕ → ℝ),
      (∀ᶠ i in u, Trial ν (s i) (V i) ∧ Curled (s i) (V i) (e i)) →
      Tendsto e u (𝓝 0) → ∀ᶠ i in u, Improves ν (s i) B δ A (V i)) :
    ∃ C > (0:ℝ), ∀ᶠ i in u, ∀ V, Trial ν (s i) V → Curled (s i) V C⁻¹ →
      Improves ν (s i) B δ C V := by
  classical
  by_contra hf
  let c (n : ℕ) := (n:ℝ)+1
  let bad (i n : ℕ) := ∃ V, Trial ν (s i) V ∧ Curled (s i) V (c n)⁻¹ ∧
    ¬ Improves ν (s i) B δ (c n) V
  have hb (n : ℕ) : ∀ᶠ i in u, bad i n := by
    have hn : ¬ ∀ᶠ i in u, ∀ V, Trial ν (s i) V → Curled (s i) V (c n)⁻¹ →
        Improves ν (s i) B δ (c n) V := fun he => hf ⟨c n, by unfold c; positivity, he⟩
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with i hi
    push Not at hi
    exact hi
  let k (i : ℕ) := Nat.findGreatest (bad i) i
  have hk : Tendsto k u atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [(eventually_ge_atTop n).filter_mono hu, hb n] with i hi hi'
    exact Nat.le_findGreatest hi hi'
  have hc : Tendsto (fun i => c (k i)) u atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp hk)
  have hv : ∀ᶠ i in u, bad i (k i) :=
    (hb 0).mono fun i hi => Nat.findGreatest_spec (P := bad i) (Nat.zero_le _) hi
  unfold bad at hv
  obtain ⟨V,hV⟩ := choice_eventually hv
  have hq := h V (fun i => (c (k i))⁻¹) (hV.mono fun _ h => ⟨h.1,h.2.1⟩) hc.inv_tendsto_atTop
  obtain ⟨i,hi,⟨Z,hZ,hσ,hp,hz⟩,hi'⟩ := (hV.and (hq.and (hc.eventually_ge_atTop A))).exists
  exact hi.2.2 ⟨Z,hZ,hσ,hp.trans hi',hz⟩

/-- A single exponent and price suffice for all normalized polar tests
on a grid. The exponent may differ after removing the gradient. -/
structure MirrorLaws (ν : Grid.Law) (u : Ultrafilter ℕ) (s : ℕ → ℝ)
    (L p q A : ℝ) : Prop where
  radius : 0 < L
  polar_gap : 2 < p
  closed_gap : 4 < q
  bound : 0 ≤ A
  polar : ∀ V : ℕ → Fin 3 → Observable, (∀ᶠ i in u, Trial ν (s i) (V i)) →
    ∀ j, Decay ν u s L p A (fun i => V i j)
  primitive : ∀ (V : ℕ → Fin 3 → Observable) (e : ℕ → ℝ),
    (∀ᶠ i in u, Trial ν (s i) (V i) ∧ Curled (s i) (V i) (e i)) → Tendsto e u (𝓝 0) →
    ∃ Z : ℕ → Observable, (∀ᶠ i in u, Reading ν (s i/4) (Z i) ∧ Scalar (Z i) ∧
      prediction (Z i) ⌊s i⌋₊ + m (s i) (grad (s i) (Z i)) ≤ A) ∧
      ∀ j, Decay ν u s L q A (fun i => V i j - grad (s i) (Z i) j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
