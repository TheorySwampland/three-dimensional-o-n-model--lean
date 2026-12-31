module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Response

/-! Recover a signed cylinder on a fixed chart by taking the
inner limit of the positive weighted experiments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset Filter Reference Carrier MeasureTheory
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Reflect.Readout (expect)
open Translation (Tilt Positive Approximates Tilted)
open scoped Classical Topology

variable {B U : Type} [Fintype B] {m N : ℕ}
    [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U} {t : Balance.Track B ρ J b G}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : ℕ → Tilt (Word B m)} {s : ℝ} {K : ℕ → Word B m → Law B}

open Translation (weight weight_support finite_mean)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {Z : ℕ → Tilt A} {p q : ℕ × ℕ → Letters A}

theorem signed_limit (h : Approximates Z p) (ht : Tilted Z p q s)
    (hp : ∀ᶠ n in atTop, Positive (Z n) s)
    {V : Finset Site} {F : (Site → A) → ℝ} (hf : DependsOn F (V : Set Site)) :
    ∀ᶠ n in atTop, Tendsto (fun j => expect (q (n,j)) F) atTop
      (𝓝 (((Z n).mean ∅ F s).re)) := by
  filter_upwards [h V,ht,hp] with n hn hd he
  let W := Translation.weight (Z n) s
  have hw : DependsOn W (↑(V ∪ (Z n).zone) : Set Site) :=
    (weight_support _ _).mono (coe_subset.mpr subset_union_right)
  have hv : DependsOn (W*F) (↑(V ∪ (Z n).zone) : Set Site) := by
    intro x y hxy
    exact congrArg₂ (· * ·) (hw hxy) (hf (fun i hi => hxy i (mem_union_left _ hi)))
  rw [he.mean]
  have ha := finite_mean (r := fun j => p (n,j)) (u := (Z n).base) hv hn
  have hb := finite_mean (r := fun j => p (n,j)) (u := (Z n).base) hw hn
  refine (ha.div hb (he.partition _).ne').congr' ?_
  filter_upwards [hd] with j hj
  simp only [Reflect.Readout.expect,hj,he.tilted]
  rfl

variable {f : Joining.Experiment.Family (ℕ × ℕ) B ν m}

theorem fixed_limit (a : ∀ j, (f.volume t j).Readings)
    (he : f.Expands (atTop.curry atTop))
    (h : Approximates T (fun j => (f.volume t j).unweighted))
    (ht : Joining.Experiment.Priced f T s)
    (hp : ∀ᶠ n in atTop, Positive (T n) s)
    {g : Word B N → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    ∀ᶠ n in atTop, Tendsto (fun j => sample (f.trial t (n,j)) 0 (box N) g)
      atTop (𝓝 (((T n).mean ∅ (response J b g) s).re)) := by
  let z := fun j => (f.volume t j).seed (a j)
  have ht' : Tilted T (fun j => (f.volume t j).unweighted)
      (fun i => Translation.Experiment.reports (z i)) s := by
    refine Translation.tilted_of_joint z (fun j => (f.volume t j).priorLaw) (fun _ => rfl) ?_
    filter_upwards [ht] with n hn
    filter_upwards [hn] with j hj
    exact (f.volume t (n,j)).paid_eq (fun _ x => hj _) _
  filter_upwards [signed_limit h ht' hp (response_local (J := J) (b := b) g),
    eventually_curry_iff.mp (he.base N)] with n hn hv
  exact hn.congr' (hv.mono fun j hj => (response_eq f t _ (a _) hj hg).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
