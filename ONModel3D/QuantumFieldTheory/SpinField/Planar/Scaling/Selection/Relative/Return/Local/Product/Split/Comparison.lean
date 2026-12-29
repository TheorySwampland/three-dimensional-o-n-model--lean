module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Moving

/-! Compare the coefficients of a grouped observation in consecutive
finite windows. At each scale the whole second group either lies
inside the later shells or beyond the earlier shells. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation (cut bracket restrict)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular Density)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A}
    {hk : K.push q = q} {e : Estimates hk}
    {ι : Type*} [DecidableEq ι] {h : Row ι hk} {k : ℕ}

private theorem bracket_partition (w : ℕ → Density ι e) (S : ℕ → Finset Site)
    (f g : ℕ → regular hk) (d : ι →₀ ℕ) (P : ℕ → Prop) :
    bracket w S f g d = bracket w S f (restrict P g) d +
      bracket w S f (restrict (fun n => ¬P n) g) d := by
  have h₁ : restrict (fun _ => True) (bracket w S f g d) = bracket w S f g d := by
    funext n
    rw [Variation.restrict,ite_eq_left trivial]
  have h₂ : (fun n => ¬P n ∧ True) = fun n => ¬P n := by
    funext n
    exact and_true _
  simpa only [h₁,h₂] using
    Variation.restrict_bracket w S P (fun _ => True) (fun _ _ => trivial) f g d

theorem grouped_compare (s t : Stage ι hk) (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    {E L : Finset (Fin (k+1))} {d : ι →₀ ℕ}
    (hE : d.degree < E.card) (hL : d.degree < L.card)
    (hEarly : ∀ i ∈ E, Early i) (hLate : ∀ i ∈ L, Early i)
    {f g F G : ℕ → regular hk} (hf : Moderate f) (hg : Moderate g)
    (hF : Close f F) (hG : Close g G) (P : ℕ → Prop)
    (hinside : ∀ i ∈ E ∪ L, Inside (innerBox r i) F)
    (hnear : ∀ i ∈ L, Inside (innerBox r i) (restrict P G))
    (hfar : ∀ i ∈ E, Away i (restrict (fun n => ¬P n) G)) :
    Close (bracket (exponential e (s.full h) (s.full_zero h₀)) s.window f g d)
      (bracket (exponential e (t.full h) (t.full_zero h₀)) t.window f g d) := by
  have hf' := hF.symm.moderate hf
  have hg' := hG.symm.moderate hg
  let W : Finset (Fin (k+1)) := ∅
  have he' (i) (hi : i ∈ E) : Inside (innerBox r i) F :=
    hinside i (Finset.mem_union_left _ hi)
  have hl' (i) (hi : i ∈ L) : Inside (innerBox r i) F :=
    hinside i (Finset.mem_union_right _ hi)
  have hn := Variation.both_inside s t he hh h₀ hL hLate hf' hl'
    (Variation.restrict_moderate P hg') hnear
  have ho (u : Stage ι hk) := Variation.outside u he hh h₀ hE hEarly hf' he'
    (Variation.restrict_moderate (fun n => ¬P n) hg') hfar
  have hc : Close (bracket (cut s e h₀ W) s.window F G d)
      (bracket (cut t e h₀ W) t.window F G d) := by
    rw [bracket_partition (cut s e h₀ W) _ _ _ _ P,
      bracket_partition (cut t e h₀ W) _ _ _ _ P]
    exact hn.add ((ho s).sub (ho t))
  exact (Variation.trim s hh e h₀ k hf hg hF hG d).trans
    (hc.trans (Variation.trim t hh e h₀ k hf hg hF hG d).symm)

theorem grouped_increment (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    {E L : Finset (Fin (k+1))} {d : ι →₀ ℕ}
    (hE : d.degree < E.card) (hL : d.degree < L.card)
    (hEarly : ∀ i ∈ E, Early i) (hLate : ∀ i ∈ L, Early i)
    {f g F G : ℕ → regular hk} (hf : Moderate f) (hg : Moderate g)
    (hF : Close f F) (hG : Close g G) (P : ℕ → Prop)
    (hinside : ∀ i ∈ E ∪ L, Inside (innerBox r i) F)
    (hnear : ∀ i ∈ L, Inside (innerBox r i) (restrict P G))
    (hfar : ∀ i ∈ E, Away i (restrict (fun n => ¬P n) G)) :
    Small (fun n =>
      Variation.covariance (Variation.evaluation (finiteWeights e h h₀ (n+1)) (cubes.box (n+1)))
        (f n) (g n) d -
      Variation.covariance (Variation.evaluation (finiteWeights e h h₀ n) (cubes.box n))
        (f n) (g n) d) := by
  have hl (n : ℕ) : n ≤ n+1 ∧ n+1 ≤ n+1 := ⟨Nat.le_succ _,le_rfl⟩
  have hr (n : ℕ) : n ≤ id n ∧ id n ≤ n+1 := ⟨le_rfl,Nat.le_succ _⟩
  have ht := grouped_compare (Stage.plain ι hk (fun n => n+1) hl) (Stage.plain ι hk id hr)
    he hh h₀ hE hL hEarly hLate hf hg hF hG P hinside hnear hfar
  rw [Stage.plain_eq e h₀ _ hl,Stage.plain_eq e h₀ _ hr] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
