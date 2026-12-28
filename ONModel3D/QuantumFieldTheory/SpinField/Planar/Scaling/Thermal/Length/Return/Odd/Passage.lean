module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage

/-! Expose an inner group on the same path as the tilted
exterior. The neutral and negative-excess comparisons use their
own exterior and short radial weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Filter NonGaussian Collision Collision.Replica
open Collision.Replica.Free (Legs)
open Collision.Replica.Gate (pack)
open Collision.Ring (Zone PlanAt Gauge Range Passage scaled fields budgetAt leftUnit rightUnitAt
  rightUnitAt_pos leftUnit_pos spinUnit spinUnit_pos scaled_expense_at scaled_load_at
  massAt tollAt)
open Harmonic.Spatial (point)
variable {K : Type} [Fintype K] [LinearOrder K] {ν : Path} {z : UnitFn}
  {Γ : Gauge} {C M T η δ u : ℝ} {r : K → ℝ} {D : K → Zone} {t : K → ℝ} {R : Finset ℝ}

theorem exposed (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hR : ∀ v ∈ R, 0 < v) (hδ : 0 < δ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {X Y : List Site} {d : ℕ},
      Range R b → Passage n r D b δ u P N X Y →
      P.length + X.length ≤ d → N.length + Y.length ≤ d →
        Gate.Exposed (ν n) |fields D z n t| (leftUnit z n) (fun j => rightUnitAt z Γ n (r j))
          (fun _ => leftUnit z n) (budgetAt z Γ n b) d (rightUnitAt z Γ n δ)
          (leftUnit z n) (rightUnitAt z Γ n u) P N X Y := by
  filter_upwards [access hp h hR,edge_quarter h hδ,(hp.active_region z).filter_mono Γ.late]
    with n ha he hf b P N X Y d hb hx hP hN
  have hleft := leftUnit_pos z n
  have hright := rightUnitAt_pos z Γ n hδ
  have hlink (i j : Site) (hij : δ/4 ≤ dist (point n i) (point n j)) :
      Replica.Free.edge (ν n) i j ≤ leftUnit z n * rightUnitAt z Γ n δ :=
    (he i j hij).trans (div_le_self (mul_pos hleft hright).le (by norm_num))
  exact {
    hr := hright.le
    hA := hleft.le
    hB := (rightUnitAt_pos z Γ n hu).le
    lenP := hP
    lenN := hN
    access := ha hb hx.front
    plus := fun _ _ => le_rfl
    minus := fun j hj => mul_le_mul_of_nonneg_left (h.anti hu (hx.size j hj)) hleft.le
    leg := fun i hi ht j hj => hlink _ _ (hx.leg i hi ht j hj)
    field := fun k i hi j hj => hlink _ _ (hx.field k _ (hf k i hi) j hj) }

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

theorem neutral (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hR : ∀ v ∈ R, 0 < v) (hδ : 0 < δ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {X Y : List Site} {d : ℕ},
      Range R b → Passage n r D b δ u P N X Y → Passage n r D b δ u P N Y X →
      P.length + X.length ≤ d → N.length + Y.length ≤ d → X.length = Y.length →
      ∀ s : Finset K,
      |scaled (ν n) z n (fields D z n t) s (P ++ pack X) (N ++ pack Y) -
        scaled (ν n) z n (fields D z n t) s P N * Cloud.site (ν n) z n X Y| ≤
      2 * tollAt d T Γ δ u X.length Y.length (P.length + N.length) * massAt Γ b P N := by
  filter_upwards [ordered hp h hc,exposed hp h hR hδ hu] with
    n ho ha b P N X Y d hb hx hy hP hN he s
  have hn := Through.neutral (ha hb hx hP hN) ho.1 (h.free n) ho.2
    (ha hb hy (by rwa [← he]) (by rwa [he])) he s
  refine le_trans (le_of_eq (congrArg abs ?_)) (transfer hn)
  simp only [scaled,Cloud.site,Gate.pack,List.length_append,List.length_map,pow_add]
  ring

theorem excess (hp : PlanAt Γ C M T η r D t) (h : Control ν z Γ)
    (hc : CapacityAt ν z Γ C M)
    (hR : ∀ v ∈ R, 0 < v) (hδ : 0 < δ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {X Y : List Site} {d : ℕ},
      Range R b → Passage n r D b δ u P N X Y →
      P.length + X.length ≤ d → N.length + Y.length ≤ d → X.length < Y.length →
      ∀ s : Finset K,
      |scaled (ν n) z n (fields D z n t) s (P ++ pack X) (N ++ pack Y)| ≤
      tollAt d T Γ δ u X.length Y.length (P.length + N.length) * massAt Γ b P N := by
  filter_upwards [ordered hp h hc,exposed hp h hR hδ hu] with
    n ho ha b P N X Y d hb hx hP hN he s
  have hn := Through.excess (ha hb hx hP hN) ho.1 (h.free n) ho.2 he s
  rw [scaled,List.length_append,List.length_append,
    show (pack X).length = X.length from List.length_map _,
    show (pack Y).length = Y.length from List.length_map _,add_add_add_comm]
  simpa only [one_mul] using transfer (c := 1) (P := P) (N := N) (d := d)
    (m := X.length) (l := Y.length) (T := T) (Γ := Γ) (δ := δ) (u := u) (b := b)
    (x := Replica.Layer.read (ν n) (fields D z n t) s (P ++ pack X) (N ++ pack Y))
    (z := z) (n := n) (by simpa only [one_mul] using hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
