module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed.Positive

/-! A stationary endpoint from one actual univariate expansion.
The input is on bounded local tests, individual local coefficients
and the two real histories. No formal stationary expansion is supplied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed

open PowerSeries Finset Filter Real
open Meet.Sparse
open scoped Classical

variable {ι J K : Type*} {l : Filter ι} {a : ι → ℝ} {H : ι → History}
    {v : ∀ s, Axis (H s)} {B : ℕ} {d : ℕ → J → ι → ℝ} {r : ℕ → K → ι → ℝ}

/-- Arbitrary relative precision on a jointly retained good set of
a marginal of the history, including random observations. -/
theorem Source.relative {T : ι → Meet.Pair} {W : ℕ → ∀ s, (T s).Ω → ℝ}
    (h : Source l a H v B) (ha : Meet.PositiveScale l a) (ht : Tests l a H v d r)
    (hc : ∀ A : ℕ, ∀ᶠ s in l,
      (H s).Accurate (a s ^ (1-1/4:ℝ)) (a s ^ A) (a s ^ A) (√(a s)))
    (hz : ∀ᶠ s in l, ∀ x ∈ (H s).law.atoms, coeff 0 ((v s).full x (H s).length) = 1)
    (ho : ∀ m, ∀ᶠ s in l, Observation (H s).law (T s)
      (fun x => evaluate (a s) m ((v s).full x (H s).length)) (W m s)) (A : ℕ) :
    ∀ᶠ m in atTop, ∀ᶠ s in l, ∃ g ⊆ (T s).atoms,
      (∑ x ∈ (T s).atoms \ g, ((T s).p x + (T s).q x) ≤ a s ^ A) ∧
      ∀ x ∈ g, 0 < (T s).q x ∧ |(T s).p x / (T s).q x - W m s x| ≤ a s ^ A ∧
        |(T s).p x / (T s).q x - 1| ≤ √(a s) := by
  refine (h.expansion ha ht hc).relative ha ?_ ?_ (h.positive ha) A
  · intro m
    filter_upwards [ho m] with s hs
    simpa only [show evaluation ((v s).path (a s)) m =
      (fun x => evaluate (a s) m ((v s).full x (H s).length)) from
        funext ((v s).evaluation_eq _ _)] using hs
  · filter_upwards [hz] with s hs x hx
    change coeff 0 (coeff 0 (embed (a s) ((v s).full x (H s).length))) = 1
    rw [coeff_embed, hs x hx, pow_zero, one_mul, map_one, coeff_zero_eq_constantCoeff_apply, map_one]

/-- Generate the common-depth hypothesis used by marker recovery from
scalar probes. Here the stationary side needs only its real record law
and the restored moments. -/
theorem Source.word {F z : ι → ℝ} {t : ι → Table} {D : ℕ} {L U V c b : ℝ}
    (h : Source l a H v B) (ha : Meet.PositiveScale l a) (ht : Tests l a H v d r)
    (hc : ∀ A : ℕ, ∀ᶠ s in l,
      (H s).Accurate (a s ^ (1-1/4:ℝ)) (a s ^ A) (a s ^ A) (√(a s)))
    (hu : 1 ≤ U) (hv : 0 ≤ V)
    (hl : ∀ᶠ s in l, ((t s).legs.card : ℝ) ≤ L * Meet.window a s)
    (hr : ∀ᶠ s in l, Meet.Marker.Restored (t s) (z s) (Meet.depth a D s) U V c)
    (hs : ∀ᶠ s in l, Subword (t s).atoms (t s).q (t s).legs
      (fun x i => |coeff 0 ((t s).leg x i).f|) (2*U))
    (hi : ∀ j p, ∀ᶠ s in l, (t s).Individual (√(a s))⁻¹ j p (√(a s))⁻¹)
    (hb : 0 ≤ b) (hf : ∀ᶠ s in l, 0 ≤ F s ∧ 1 + F s ≤ exp (b * Meet.depth a D s))
    (ho : ∀ m, ∀ᶠ s in l, (t s).Observed (H s).law
      (fun x => evaluate (a s) m ((v s).full x (H s).length)) m (F s)) :
    Meet.Marker.Word l a D t z L U V c := by
  refine marker ha (h.expansion ha ht hc) hu hv hl hr hs hi hb hf (fun m => ?_)
  filter_upwards [ho m] with s hs
  simpa only [show evaluation ((v s).path (a s)) m =
    (fun x => evaluate (a s) m ((v s).full x (H s).length)) from
      funext ((v s).evaluation_eq _ _)] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Fixed
