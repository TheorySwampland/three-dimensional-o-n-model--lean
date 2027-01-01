module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Core

/-! Use the physical word and gate functions together. Only
walls that occur on an actual chain need an inverse equation.
Geometry checks every constituent of their signed averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable)
open Finset WordJet PowerSeries
open Cut (Atom Key)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k : ℕ} {H K M ε δ : ℝ}

abbrev Words (t : F.Tone) := Multiset (Atom (form t))
abbrev Gates (t : F.Tone) := Key (form t) κ
abbrev wall (b : Book κ) (t : F.Tone) := (b.scheme (form t)).wall
abbrev code (b : Book κ) (t : F.Tone) := program b.base b.inner b.outer t

def assign (u : Words t → ℝ) (v : Gates t → ℝ) : Slot t → ℝ := Sum.elim u v

def Valid (b : Book κ) (t : F.Tone) (ε : ℝ) (j : ℕ) :=
  ∀ i, ∀ z ∈ (code b t).factors i, Suitable ε b.base b.inner b.outer t j z

variable [DecidableEq κ]

def fill (b : Book κ) (t : F.Tone) (f : Words t → Direction) : Slot t → Direction
  | .inl w => f w
  | .inr (i,l,x,y) => Arm.inverse ((wall b t i l).matrix C f) x y

structure Realization (b : Book κ) (t : F.Tone) where
  point : Words t → ℝ
  gate : Gates t → ℝ
  exact : ∀ i, ∀ l < (form t).2.2 i + 1,
    (wall b t i l).Exact point (Matrix.of fun x y => gate (i,l,x,y))

def Realization.value (r : Realization b t) := (code b t).finish (RingHom.id ℝ) (assign r.point r.gate)

structure Initial (b : Book κ) (t : F.Tone) (ε : ℝ) (j : ℕ)
    (r : Realization b t) (f : Words t → Direction) (K δ : ℝ) : Prop where
  source : ∀ w, Ready ε t j w → |coeff 0 (f w)| ≤ K^(w.card+1)
  target : ∀ w, Ready ε t j w → |r.point w| ≤ K^(w.card+1)
  close : ∀ w, Ready ε t j w → |coeff 0 (f w)-r.point w| ≤ δ * K^(w.card+1)

variable {r : Realization b t} {f : Words t → Direction}
    (hw : (b.scheme (form t)).Bounded L H)
    (hK : 1 ≤ K) (hd : 0 ≤ δ)
    (hs : δ * Cut.Wall.feeAt κ L H K ≤ 1)
    (hi : Initial b t ε j r f K δ)
    (hv : Valid b t ε j)

include hw hK hd hs hi
theorem Initial.stable {i : Chain (form t)} {l : ℕ}
    (hl : l < (form t).2.2 i + 1)
    (he : (wall b t i l).Checks (Ready ε t j)) :
    let W := wall b t i l
    W.Stable f ∧ Meet.Graph.Entries realNorm
      ((Arm.inverse (W.matrix C f)).map (coeff 0) - Matrix.of fun x y => r.gate (i,l,x,y))
      (2 * δ * Cut.Wall.feeAt κ L H K) :=
  (r.exact i l hl).stable (hw i l hl) hK hd (fun x y z => hi.close _ (he x y z)) hs

include hv in
theorem Initial.recovery {K₀ : ℝ} (hk : K ≤ K₀) (h₄ : 4 ≤ K₀)
    (hf : 2 * Cut.Wall.feeAt κ L H K ≤ K₀) :
    ∀ i, ∀ z ∈ (code b t).factors i,
      |coeff 0 (fill b t f z)| ≤ K₀^Cut.length z ∧
      |assign r.point r.gate z| ≤ K₀^Cut.length z ∧
      |coeff 0 (fill b t f z) - assign r.point r.gate z| ≤ δ * K₀^Cut.length z := by
  intro i z hz
  have hh := hv i z hz
  rcases z with w | ⟨a,l,x,y⟩
  · have he := pow_le_pow_left₀ (zero_le_one.trans hK) hk (w.card+1)
    exact ⟨(hi.source w hh).trans he,(hi.target w hh).trans he,
      (hi.close w hh).trans (mul_le_mul_of_nonneg_left he hd)⟩
  obtain ⟨hl,he⟩ := hh
  obtain ⟨h₁,h₂⟩ := hi.stable hw hK hd hs hl he
  rw [Cut.length,pow_one]
  refine ⟨(h₁.2.2 x y).trans h₄,((r.exact a l hl).bound x y).trans (by linarith only [h₄]),
    (h₂ x y).trans ?_⟩
  rw [mul_right_comm,mul_comm _ δ]
  exact mul_le_mul_of_nonneg_left hf hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
