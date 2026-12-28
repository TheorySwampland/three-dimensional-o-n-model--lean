module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Approx

/-!
# Extending an intact chart by fresh lattice labels

Assign distinct labels outside the intact region to every remaining
vertex. All windows inside the panel, the graph and its weights stay
unchanged. This permits an arbitrary entrance vertex in a source
word, without assuming that the original chart is one-to-one there.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory Filter NonGaussian Bridge
open Bridge.Prediction (region)
open Long.Cone.State (Window place)
open Long.Cone.Order (Medium Windows)
open Long.Cone.Calm (Chosen)
open Relative.Probe (frame)
open Height.Wave (Space)
open Arrival
open scoped ENNReal

structure Extension (S : Arrival) (M v : ℕ) where
  loc : S.I → Site
  P : Site → S.I
  inverse : Function.LeftInverse P loc
  inside : ∀ x, S.loc x ∈ region S.o (M*2^v) → loc x = S.loc x
  outside : ∀ x, S.loc x ∉ region S.o (M*2^v) → loc x ∉ region S.o (M*2^v)
  same : ∀ z ∈ region S.o (M*2^v), P z = S.P z

namespace Extension

variable {S : Arrival} {M v : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {δ ρ : ℝ} {f : Space → ℝ}

theorem exists_of_ready (h : S.Ready M v) : Nonempty (Extension S M v) := by
  classical
  let A := region S.o (M*2^v)
  let e := Set.Infinite.natEmbedding _ A.finite_toSet.infinite_compl
  let b := fun x => e (Fintype.equivFin S.I x).val
  have hi : Function.Injective b :=
    e.injective.comp (Fin.val_injective.comp (Fintype.equivFin S.I).injective)
  let L := fun x => if S.loc x ∈ A then S.loc x else (b x).val
  have hin (x) (hx : S.loc x ∈ A) : L x = S.loc x := ite_eq_left hx
  have hout (x) (hx : S.loc x ∉ A) : L x ∉ A := by
    rw [show L x = (b x).val from ite_eq_right hx]
    exact (b x).property
  have hl : Function.Injective L := by
    intro x y he
    by_cases hx : S.loc x ∈ A
    · rw [hin _ hx] at he
      by_cases hy : S.loc y ∈ A
      · rw [hin _ hy] at he
        exact (h.left _ hx).symm.trans ((congrArg S.P he).trans (h.left _ hy))
      · exact (hout y hy (he ▸ hx)).elim
    · by_cases hy : S.loc y ∈ A
      · rw [hin _ hy] at he
        exact (hout x hx (he.symm ▸ hy)).elim
      · simp only [L, ite_eq_right hx, ite_eq_right hy] at he
        exact hi (Subtype.ext he)
  have : Nonempty S.I := ⟨S.a⟩
  refine ⟨⟨L, Function.invFun L, Function.leftInverse_invFun hl, hin, hout, ?_⟩⟩
  intro z hz
  have he : L (S.P z) = z := (hin _ (by rw [h.right _ hz]; exact hz)).trans (h.right _ hz)
  exact (congrArg (Function.invFun L) he).symm.trans (Function.leftInverse_invFun hl _)

variable (T : Extension S M v)

@[reducible] def relabel : Arrival := {S with loc := T.loc, P := T.P}

theorem loc_eq (hM : 16 ≤ M) {x : S.I} (hx : x ∈ S.panel v) :
    T.loc x = S.loc x := T.inside _ (panel_subset hM (mem_panel.mp hx))

theorem panel_eq (hM : 16 ≤ M) : T.relabel.panel v = S.panel v := by
  ext x
  rw [mem_panel, mem_panel]
  change T.loc x ∈ frame S.o v ↔ S.loc x ∈ frame S.o v
  by_cases hx : S.loc x ∈ region S.o (M*2^v)
  · rw [T.inside _ hx]
  exact iff_of_false (fun h => T.outside _ hx (panel_subset hM h))
    fun h => hx (panel_subset hM h)

theorem row_eq (hM : 16 ≤ M) : T.relabel.row v = S.row v := by
  simp only [Arrival.row, T.panel_eq hM]

theorem ready (hM : 16 ≤ M) (h : S.Ready M v) : T.relabel.Ready M v := by
  refine ⟨h.nonneg,h.upper,fun x _ => T.inverse x,?_,?_,T.outside _ h.outside,?_⟩
  · intro z hz
    change T.loc (T.P z) = z
    rw [T.same _ hz, T.inside _ (show S.loc (S.P z) ∈ region S.o (M*2^v) by
      rw [h.right _ hz]; exact hz), h.right _ hz]
  · intro z hz
    change S.q (T.P z) = 1
    rw [T.same _ hz]
    exact h.clock _ hz
  · rw [T.row_eq hM]
    exact h.row_pos

theorem bounds (hM : 16 ≤ M) (h : S.Bounds ν v) : T.relabel.Bounds ν v := by
  constructor
  · intro x hx y hy
    rw [T.panel_eq hM] at hx hy
    change twoPoint ν (T.loc x - T.loc y) / 2 ≤ response S.graph S.q x y
    rw [T.loc_eq hM hx,T.loc_eq hM hy]
    exact h.lower _ hx _ hy
  · intro x hx y hy
    rw [T.panel_eq hM] at hx hy
    change response S.graph S.q x y ≤ factor v * twoPoint ν (T.loc x - T.loc y)
    rw [T.loc_eq hM hx,T.loc_eq hM hy]
    exact h.upper _ hx _ hy
  · intro x hx y hy z hz
    rw [T.panel_eq hM] at hx hy hz
    change pairResponse S.graph S.q x y z ≤ factor v * Chain.Lattice.vertex ν (T.loc x) (T.loc y) (T.loc z)
    rw [T.loc_eq hM hx,T.loc_eq hM hy,T.loc_eq hM hz]
    exact h.marked _ hx _ hy _ hz

theorem interior (hM : 16 ≤ M)
    (h : Weak.Interior ν (Relative.Weak.State.ofGraph S.graph S.q S.P) (frame S.o v) δ) :
    Weak.Interior ν (Relative.Weak.State.ofGraph T.relabel.graph T.relabel.q T.relabel.P)
      (frame T.relabel.o v) δ :=
  Mark.interior_approx S.graph (fun z hz => T.same z (panel_subset hM hz)) h

theorem ball_iff (hM : 16 ≤ M) (hρ : ρ < 16) (x : S.I) :
    ‖place v S.o (T.loc x)‖ ≤ ρ ↔ ‖place v S.o (S.loc x)‖ ≤ ρ := by
  by_cases hx : x ∈ S.panel v
  · rw [T.loc_eq hM hx]
  apply iff_of_false
  · intro hb
    have hm : x ∈ T.relabel.panel v := place_panel (S := T.relabel) hρ hb
    exact hx (T.panel_eq hM ▸ hm)
  exact fun hb => hx (place_panel hρ hb)

theorem value_eq (hM : 16 ≤ M) (hρ : ρ < 16) (hf : Window f ρ) (x : S.I) :
    f (place v S.o (T.loc x)) = f (place v S.o (S.loc x)) := by
  by_cases hx : x ∈ S.panel v
  · rw [T.loc_eq hM hx]
  have hn : ¬ ‖place v S.o (S.loc x)‖ ≤ ρ := fun hb => hx (place_panel hρ hb)
  rw [hf.outside _ (lt_of_not_ge (hn ∘ (T.ball_iff hM hρ x).mp)), hf.outside _ (lt_of_not_ge hn)]

theorem raw_eq (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q)
    (hM : 16 ≤ M) (hρ : ρ < 16) (hf : Window f ρ) :
    (medium hν v T.relabel hq).raw f = (medium hν v S hq).raw f :=
  funext fun x => congrArg ENNReal.ofReal (T.value_eq hM hρ hf x)

theorem mark_eq (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q)
    (hM : 16 ≤ M) (hρ : ρ < 16) (hf : Window f ρ) :
    (medium hν v T.relabel hq).mark f = (medium hν v S hq).mark f :=
  funext fun x => congrArg (fun a => ENNReal.ofReal
    (a / ((medium hν v S hq).volume * (medium hν v S hq).time))) (T.value_eq hM hρ hf x)

theorem active_eq (hM : 16 ≤ M) : active v T.relabel = active v S := by
  funext x
  rw [active, active, T.row_eq hM]

end Extension

theorem chosen_of_extension {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : ℕ → Arrival} {v : ℕ → ℕ} {M : ℕ} {ρ : ℝ} {𝒰 : Filter ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hq : ∀ i, 0 ≤ (S i).q)
    (T : ∀ i, Extension (S i) M (v i)) (hM : 16 ≤ M) (hρ : ρ < 16)
    {σ τ : ∀ i, (S i).I → ℝ≥0∞}
    (hc : Chosen 𝒰 (media hν v (fun i => (T i).relabel) hq) ρ σ τ) :
    Chosen 𝒰 (media hν v S hq) ρ σ τ := by
  intro l φ hl hφ ε hε
  obtain ⟨δ,hδ,h⟩ := hc l φ hl hφ ε hε
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with i hi B hB hb hm
  have he : l.map (media hν v (fun i => (T i).relabel) hq i).mark =
      l.map (media hν v S hq i).mark :=
    List.map_congr_left fun g hg => (T i).mark_eq hν (hq i) hM hρ (hl g hg)
  have hφ' : (media hν v (fun i => (T i).relabel) hq i).mark φ =
      (media hν v S hq i).mark φ := (T i).mark_eq hν (hq i) hM hρ hφ
  specialize hi B hB (fun r x hx => ((T i).ball_iff hM hρ x).mpr (hb r x hx))
  rw [he,hφ'] at hi
  exact hi hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
