module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Occupation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Replay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Clear

/-! A marked pair can be charged either to two inner segments or
to a late excursion on just one bridge. The other bridge then pays
only a single three-site insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Qualification
open IntegerCharge.Growth.History (State)

variable {ν : State} {V : Annulus} {j N s δ t : ℕ} {x y z : Site} {R L U : ℝ}

@[expose] noncomputable def exception (ν : State) (V : Annulus) (N j t δ : ℕ) (R L : ℝ)
    (x : Site) :=
  (marked ν N j x).read (fun u => Nearby V j x u ∧ Bad x t δ R L u)

@[expose] noncomputable def coupled (ν : State) (V : Annulus) (N j : ℕ) (S L : ℝ)
    (x y : Site) :=
  (marked ν N j x).joint (marked ν N j y)
    (fun u v => Nearby V j x u ∧ Nearby V j y v ∧ Clear x y S L u v)

@[expose] noncomputable def accepted (ν : State) (V : Annulus) (N j s δ : ℕ) (R : ℝ)
    (z x y : Site) :=
  (marked ν N j x).joint (marked ν N j y) (Admissible V j s δ R z)

theorem exception_nonneg (ν : State) (V : Annulus) (N j t δ : ℕ) (R L : ℝ) (x : Site) :
    0 ≤ exception ν V N j t δ R L x := Table.read_nonneg ..

theorem pair_price (ho : Occupation ν V U N j) (ht : 20 * (t:ℝ) ≤ V.a * 2^j)
    (hx : x ∈ around z (10*t)) (hy : y ∈ around z (10*t))
    (hd : 10*t ≤ δ) (hs : 4*δ ≤ s) (hl : 4 * (δ:ℝ) < L) (R : ℝ) :
    accepted ν V N j s δ R z x y ≤ coupled ν V N j ((s:ℝ)/4) L x y +
      (exception ν V N j t δ R L x + exception ν V N j t δ R L y) *
        (U * amplitude ν (2^j)) := by
  let P (q : Site) (u : Leg N) := Nearby V j q u
  let Q (q : Site) (u : Leg N) := P q u ∧ Bad q t δ R L u
  let M := marked ν N j
  let H (u v : Leg N) := (Q x u ∧ P y v) ∨ (P x u ∧ Q y v)
  have hh : accepted ν V N j s δ R z x y ≤ coupled ν V N j ((s:ℝ)/4) L x y +
      (M x).joint (M y) H := by
    refine Table.cover _ _ ?_
    rintro u v ⟨hu,hv,hf⟩
    have ha := nearby_of_admitted hu hx ht
    have hb := nearby_of_admitted hv hy ht
    by_cases he : Bad x t δ R L u
    · exact .inr (.inl ⟨⟨ha,he⟩,hb⟩)
    by_cases hg : Bad y t δ R L v
    · exact .inr (.inr ⟨ha,hb,hg⟩)
    exact .inl ⟨ha,hb,clear hf hx hy hd hs hl he hg⟩
  refine hh.trans (add_le_add_right ?_ _)
  have hf := Table.cover (M x) (M y) (F := H)
    (G := fun u v => Q x u ∧ P y v) (H := fun u v => P x u ∧ Q y v) (fun _ _ h => h)
  rw [Table.product,Table.product] at hf
  refine hf.trans ?_
  rw [add_mul,mul_comm (exception ν V N j t δ R L y)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (ho y) (Table.read_nonneg ..))
    (mul_le_mul_of_nonneg_right (ho x) (Table.read_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
