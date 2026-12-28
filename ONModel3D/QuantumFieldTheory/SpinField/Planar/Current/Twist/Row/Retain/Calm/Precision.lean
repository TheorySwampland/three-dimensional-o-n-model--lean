module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Strict

/-!
# One precision for every local word of bounded length

Moving the panel to the origin leaves a finite set of words.
For the neutral words the free readings are strictly positive.
A finite minimum converts an additive upper comparison into a
relative estimate valid after any further decrease of the clocks.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory Filter NonGaussian Bridge Bridge.Arm Bridge.Chain
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open Relative.Probe (frame frame_outside)
open Prediction (region mem_region)
open Dipole (corr)
open Qualification (amplitude amplitude_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p A : ℝ}

private theorem all_lists (B : Finset Site) (m : ℕ) (F : List Site → ℝ → Prop)
    (h : ∀ X, ∀ᶠ δ in 𝓝[>] (0:ℝ), F X δ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ X : List Site, X.length ≤ m → (∀ x ∈ X, x ∈ B) → F X δ := by
  induction m generalizing F with
  | zero =>
    filter_upwards [h []] with δ he X hX _
    have hx : X = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hX)
    rwa [hx]
  | succ m ih =>
    have ht : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x ∈ B, ∀ X : List Site, X.length ≤ m →
        (∀ y ∈ X, y ∈ B) → F (x::X) δ :=
      (eventually_all_finset B).mpr fun x _ => ih (fun X => F (x::X)) fun X => h _
    filter_upwards [h [],ht] with δ he hl X hX hm
    cases X with
    | nil => exact he
    | cons x X =>
      exact hl x (hm x List.mem_cons_self) X (Nat.le_of_succ_le_succ hX)
        fun y hy => hm y (List.mem_cons_of_mem _ hy)

private theorem word_min (hν : IsFreeBoundaryState betaChi ν) (v m : ℕ) :
    ∃ d > (0:ℝ), ∀ (o : Site) (X Y : List Site), X.length ≤ m → X.length = Y.length →
      (∀ z ∈ X ++ Y, z ∈ frame o v) → d ≤ corr ν (labels X / labels Y) := by
  let B := box (16*2^v)
  have h : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ X : List Site, X.length ≤ m → (∀ x ∈ X, x ∈ B) →
      ∀ Y : List Site, Y.length ≤ m → (∀ y ∈ Y, y ∈ B) →
        X.length = Y.length → δ ≤ corr ν (labels X / labels Y) := by
    apply all_lists
    intro X
    apply all_lists
    intro Y
    by_cases he : X.length = Y.length
    · have hp : 0 < corr ν (labels X / labels Y) := by
        rw [StatisticalMechanics.free_unique hν free_at_chi]
        exact Bridge.Separation.neutral_pos betaChi_pos X Y he
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hp)] with δ hδ _ using le_of_lt hδ
    · exact .of_forall fun _ he' => (he he').elim
  obtain ⟨d,hd,hpos⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨d,hpos,fun o X Y hm he hl => ?_⟩
  let f := fun x : Site => -o+x
  have hmem (L : List Site) (hp : ∀ x ∈ L, x ∈ frame o v) : ∀ x ∈ L.map f, x ∈ B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    rw [show f x = x-o by unfold f; abel]
    exact mem_region.mp (frame_outside _ _ (hp x hx))
  have hk := hd (X.map f) (by simpa using hm)
    (hmem _ fun x hx => hl x (List.mem_append_left _ hx)) (Y.map f) (by simpa [← he] using hm)
    (hmem _ fun y hy => hl y (List.mem_append_right _ hy)) (by simpa using he)
  rw [← relabel_labels,← relabel_labels,← map_div] at hk
  rw [StatisticalMechanics.free_unique hν free_at_chi] at hk ⊢
  exact hk.trans_eq (Periodic.translate o _)

theorem comparable (hν : IsFreeBoundaryState betaChi ν) (v : ℕ) :
    ∃ d > (0:ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ d → ∀ S : Arrival,
      Local.Interior ν S v δ → Comparable ν S v := by
  obtain ⟨ε,hε,hmin⟩ := word_min hν v (2*v+2)
  refine ⟨min ε (1/((v:ℝ)+1)), by positivity, fun {δ} hδ hd S h => ?_⟩
  obtain ⟨hε',hd'⟩ := le_min_iff.mp hd
  have hlen : (v:ℝ) ≤ δ⁻¹ := by
    have h₀ := (le_div_iff₀ (by positivity)).mp hd'
    rw [← one_div, le_div_iff₀ hδ]
    nlinarith only [h₀,hδ]
  have hu {r : S.I → ℝ} (hr : r ≤ S.q) :
      Weak.Strong ν (state S r) (frame S.o v) δ :=
    Mark.weaken_approx h.toStrong hr
  constructor
  · intro r hr x hx y hy
    have he := hmin S.o [x] [y] (by simp) rfl (by simp [hx,hy])
    simp only [labels_cons,labels_nil,mul_one,Dipole.corr_dipole hν] at he
    exact ((hu hr).pair _ hx _ hy).trans (by rw [two_mul]; gcongr; exact hε'.trans he)
  · intro r hr x hx y hy z hz
    have he := hmin S.o [x,x] [y,z] (by simp) rfl (by simp [hx,hy,hz])
    simp only [labels_cons,labels_nil,mul_one] at he
    have hp : δ ≤ fourPoint ν x x y z := hε'.trans he
    exact ((hu hr).visit _ hx _ hy _ hz).trans (by rw [two_mul]; gcongr)
  · intro r hr X Y hm he hxy u hu' w hw
    have hp := hmin S.o (X++X) ((Y++Y)++[u,w])
      (by simp only [List.length_append]; omega) (by simp; omega) (by
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
        rintro z ((hz|hz)|(hz|hz)|rfl|rfl)
        · exact hxy z (List.mem_append_left _ hz)
        · exact hxy z (List.mem_append_left _ hz)
        · exact hxy z (List.mem_append_right _ hz)
        · exact hxy z (List.mem_append_right _ hz)
        · exact hu'
        · exact hw)
    have hh : δ ≤ corr ν (Relative.Weak.source X Y u w) := by
      simp only [Dipole.Label.labels_append,labels_cons,labels_nil,mul_one] at hp
      rw [Relative.Weak.source,div_pow,sq,sq,div_div]
      exact hε'.trans hp
    refine ((hu hr).source X Y ((Nat.cast_le.mpr hm).trans hlen) hxy _ hu' _ hw).trans ?_
    rw [two_mul]
    exact add_le_add le_rfl hh

theorem precision (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p) (hp' : p < 3) (v : ℕ) :
    ∃ ε > (0:ℝ), ∀ {δ : ℝ}, 0 < δ → δ ≤ ε → ∀ {M : ℕ} {S : Arrival},
      S.Ready M v → Indexed S → S.Bounds ν v → Local.Interior ν S v δ →
      Adaptive.Record ν p A v → 3 ≤ v → Fit ν p A M S v := by
  obtain ⟨d,hd,hc⟩ := comparable hν v
  obtain ⟨e,he,hs⟩ := Weak.uniform v (fun m δ =>
    ∀ r ≤ 2^v, Weak.Safe ν m r (72 * amplitude ν (r/4)) δ) fun m =>
      Weak.uniform (2^v) (fun r δ => Weak.Safe ν m r (72 * amplitude ν (r/4)) δ)
        fun r => Weak.safe hν m r (mul_pos (by norm_num) (amplitude_pos hν _))
  have hl := Local.allowance_pos hν hp hp' v
  have hg : 0 < grain ν p hν hp hp' v :=
    ((Weak.grain hν hp hp').choose_spec.choose_spec.2.2.2 (5+v)).choose_spec.1
  refine ⟨min (min d e) (min _ _),lt_min (lt_min hd he) (lt_min hl hg),?_⟩
  intro δ hδ hle M S h0 hi hb hh hr h3
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hle
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  exact ⟨h0,hi,hb,hc hδ (le_min_iff.mp h₁).1 _ hh,hr,h3,
    fun _ _ _ => hh.mono hδ h₃, fun _ _ _ => hh.mono hδ h₄,
    δ,hδ,hh,hs hδ (le_min_iff.mp h₁).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
