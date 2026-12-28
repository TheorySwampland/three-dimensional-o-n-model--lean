module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Shield

/-! The scalar sparse expansion and the last-ring word from a common
fine input experiment. Both the real screening and the formal separation
are derived before recovering the ordinary stationary observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset Filter Real
open Meet.Sparse

variable {ι E J K : Type*} [NormedAddCommGroup E] {l : Filter ι}
    {H : ι → History} {v : ∀ s, Fixed.Axis (H s)}
    {y : ι → ℤ → E} {u : ι → ℤ → ℝ} {a w : ι → ℝ}
    {M B N : ℕ} {L C c : ℝ} {P : ι → Set Meet.Report}
    {d : ℕ → J → ι → ℝ} {r : ℕ → K → ι → ℝ}

/-- From local dual probes, common-box potentials, real reports and
bounded local tests to the magnetic slot on the selected depth. -/
theorem Barriers.word {t : ι → Table} {z Z F : ι → ℝ} {D : ℕ} {R U V θ b : ℝ}
    (h : Barriers l a H v) (hn : Neighborhood l a H v N)
    (ht : Fixed.Tests l a H v d r)
    (hr : Meet.LocalReports l w M y u L B P) (hL : 0 < L) (hM : 0 < M)
    (hs : Meet.Small l (fun s => y s 0) w) (hw : ∀ᶠ s in l, 0 < w s)
    (hu : Meet.Envelope l (fun s => L * Meet.window a s) w (fun s j => |u s j|))
    (ha : a = Meet.scale (fun s => y s 0) w M) (hc : 0 < c)
    (he : ∀ᶠ s in l, (H s).Shield (exp (C * Meet.window a s - c * Meet.window a s ^ 3)))
    (hj : ∀ᶠ s in l, ∀ i < (H s).length,
      ((H s).step i).joint.data ∈ Meet.Report.data '' (P s) ∧
      ((H s).step i).prior.data ∈ Meet.Report.data '' (P s))
    (hU : 1 ≤ U) (hV : 0 ≤ V)
    (hl : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ R * Meet.window a s)
    (hz : ∀ᶠ s in l, Meet.Marker.Restored (t s) (z s) (Meet.depth a D s) U V θ)
    (hZ : ∀ᶠ s in l, Meet.Marker.Restored (t s).actual (Z s) (Meet.depth a D s) U V θ)
    (hi : ∀ j p, ∀ᶠ s in l, (t s).Individual (√(a s))⁻¹ j p (√(a s))⁻¹)
    (hb : 0 ≤ b) (hf : ∀ᶠ s in l, 0 ≤ F s ∧ 1 + F s ≤ exp (b * Meet.depth a D s))
    (ho : ∀ m, ∀ᶠ s in l, (t s).Observed (H s).law
      (fun x => Fixed.evaluate (a s) m ((v s).full x (H s).length)) m (F s)) :
    Meet.Marker.Word l a D t z R U V θ := by
  have hpos : Meet.PositiveScale l a := ha.symm ▸ hs.positive hw hM
  exact (h.source hpos hn).word hpos ht
    (Meet.Sparse.of_reports hr hL hM hs hw hu ha hc he hn.length hj)
    hU hV hl hz (hZ.mono fun _ h => Table.actual_subword h) hi hb hf ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
