module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage.Toll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage.Exposed

/-! The inner word can contain a short pair of arbitrarily small
diameter. One crossing replaces its negative endpoint unit by the
exterior unit. Remaining signed doses stay in the estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open NonGaussian Replica Filter
open Free (Dose Legs)
open Gate (pack)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {z : UnitFn}
  {Γ : Gauge} {Δ C M T η δ u : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {R : Finset ℝ}

private theorem transfer {P N : Legs} {b : Site → ℝ} {m l n d : ℕ} {x c : ℝ}
    (hb : |x| ≤ c * Gate.expense d T (rightUnitAt z Γ n δ) (leftUnit z n)
      (rightUnitAt z Γ n u) m l (P.length + N.length) *
      Probe.load (fun _ => leftUnit z n) (budgetAt z Γ n b) P N) :
    |spinUnit z n ^ (P.length + N.length + (m+l)) * x| ≤
      c * tollAt d T Γ δ u m l (P.length + N.length) * massAt Γ b P N := by
  rw [abs_mul,abs_of_pos (pow_pos (spinUnit_pos z n) _)]
  refine (mul_le_mul_of_nonneg_left hb (pow_pos (spinUnit_pos z n) _).le).trans_eq ?_
  rw [← scaled_expense_at z n,← scaled_load_at z Γ n,pow_add]
  ac_rfl

theorem PlanAt.neutral (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hR : ∀ v ∈ R, 0 < v) (hδ : 0 < δ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {X Y : List Site} {d : ℕ},
      Range R b → Passage n r D b δ u P N X Y → Passage n r D b δ u P N Y X →
      P.length + X.length ≤ d → N.length + Y.length ≤ d → X.length = Y.length →
      ∀ s : Finset K,
      |scaled ν z n (fields D z n t) s (P ++ pack X) (N ++ pack Y) -
        scaled ν z n (fields D z n t) s P N * Cloud.site ν z n X Y| ≤
      2 * tollAt d T Γ δ u X.length Y.length (P.length + N.length) * massAt Γ b P N := by
  filter_upwards [hp.ordered h hc,hp.exposed h hR hδ hu] with
    n ho ha b P N X Y d hb hx hy hP hN he s
  have hn := (ha hb hx hP hN).neutral ho.1 h.free ho.2
    (ha hb hy (by rwa [← he]) (by rwa [he])) he s
  refine le_trans (le_of_eq (congrArg abs ?_)) (transfer hn)
  simp only [scaled,Cloud.site,Gate.pack,List.length_append,List.length_map,pow_add]
  ring

theorem PlanAt.excess (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hR : ∀ v ∈ R, 0 < v) (hδ : 0 < δ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {X Y : List Site} {d : ℕ},
      Range R b → Passage n r D b δ u P N X Y →
      P.length + X.length ≤ d → N.length + Y.length ≤ d → X.length < Y.length →
      ∀ s : Finset K,
      |scaled ν z n (fields D z n t) s (P ++ pack X) (N ++ pack Y)| ≤
      tollAt d T Γ δ u X.length Y.length (P.length + N.length) * massAt Γ b P N := by
  filter_upwards [hp.ordered h hc,hp.exposed h hR hδ hu] with
    n ho ha b P N X Y d hb hx hP hN he s
  have hn := (ha hb hx hP hN).excess ho.1 h.free ho.2 he s
  rw [scaled,List.length_append,List.length_append,
    show (pack X).length = X.length from List.length_map _,
    show (pack Y).length = Y.length from List.length_map _,add_add_add_comm]
  simpa only [one_mul] using transfer (c := 1) (P := P) (N := N) (d := d)
    (m := X.length) (l := Y.length) (T := T) (Γ := Γ) (δ := δ) (u := u) (b := b)
    (x := Layer.read ν (fields D z n t) s (P ++ pack X) (N ++ pack Y))
    (z := z) (n := n) (by simpa only [one_mul] using hn)

theorem Plan.neutral (hp : Plan Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Capacity ν z Δ C M)
    (hR : ∀ v ∈ R, 0 < v) (hδ : 0 < δ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs} {X Y : List Site} {d : ℕ},
      Range R b → Passage n r D b δ u P N X Y → Passage n r D b δ u P N Y X →
      P.length + X.length ≤ d → N.length + Y.length ≤ d → X.length = Y.length →
      ∀ s : Finset K,
      |scaled ν z n (fields D z n t) s (P ++ pack X) (N ++ pack Y) -
        scaled ν z n (fields D z n t) s P N * Cloud.site ν z n X Y| ≤
      2 * toll d T Δ δ u X.length Y.length (P.length + N.length) * mass Δ b P N :=
  hp.general.neutral (h.control hg) hc.general hR hδ hu

theorem Plan.excess (hp : Plan Δ C M T η r D t) (h : Regular ν z Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hc : Capacity ν z Δ C M)
    (hR : ∀ v ∈ R, 0 < v) (hδ : 0 < δ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs} {X Y : List Site} {d : ℕ},
      Range R b → Passage n r D b δ u P N X Y →
      P.length + X.length ≤ d → N.length + Y.length ≤ d → X.length < Y.length →
      ∀ s : Finset K,
      |scaled ν z n (fields D z n t) s (P ++ pack X) (N ++ pack Y)| ≤
      toll d T Δ δ u X.length Y.length (P.length + N.length) * mass Δ b P N :=
  hp.general.excess (h.control hg) hc.general hR hδ hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
