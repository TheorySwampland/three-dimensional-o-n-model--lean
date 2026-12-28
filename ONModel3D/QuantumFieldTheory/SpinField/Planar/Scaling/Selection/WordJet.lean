module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

/-! High-order changes of base for words of forecasts on separated
terminal rings. The stationary comparison uses only a single true
endpoint. The two-moving-point comparison recovers every prescribed
test degree. All estimates run on the original filter of visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet

open Asymptotics Filter Finset PowerSeries Real
open Meet.Sparse

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {a z w : ι → ℝ} {y : ι → E} {M : ℕ} {L B K c : ℝ}

/-- A moving word and its ordinary stationary magnetic moment. The
length bound, zero-degree subword bound and recovery constants are
fixed before choosing a depth multiplier. The single-coefficient
thresholds and raw mark growth may depend on that multiplier. -/
theorem ordinary {t : ℕ → ι → Table} {p : ℕ → ι → FormalMultilinearSeries ℝ E ℝ}
    (hs : Meet.Small l y w) (hw : ∀ᶠ s in l, 0 < w s) (hM : 0 < M)
    (ha : a = Meet.scale y w M) (hb : 1 ≤ B) (hk : 0 ≤ K) (hc : 0 < c)
    (h : ∀ᶠ D in atTop,
      (∀ᶠ s in l, ((t D s).legs.card : ℝ) ≤ L * Meet.window a s) ∧
      (∀ᶠ s in l, Meet.Marker.Restored (t D s) (z s) (Meet.depth a D s) B K c) ∧
      (∀ᶠ s in l, Subword (t D s).atoms (t D s).q (t D s).legs
        (fun x i => |coeff 0 ((t D s).leg x i).f|) (2*B)) ∧
      (∀ j d, ∀ᶠ s in l, (t D s).Individual (√(a s))⁻¹ j d (√(a s))⁻¹) ∧
      ∃ (H : ι → History) (u : ∀ s, Thread.Path (H s)) (k b : ℕ) (F : ι → ℝ) (d : ℝ),
        Thread.Reports l a H u k b ∧
        (∀ᶠ s in l, ∑ x ∈ (H s).law.atoms, (H s).law.q x ≤ 1) ∧
        (∀ R : ℕ, ∀ᶠ s in l,
          (H s).Accurate (a s ^ (1-1/4:ℝ)) (a s ^ R) (a s ^ R) (√(a s))) ∧
        (∀ᶠ s in l, ∀ x ∈ (H s).law.atoms, coeff 0 ((u s).second x (H s).length) = 1) ∧
        0 ≤ d ∧ (∀ᶠ s in l, 0 ≤ F s ∧ 1 + F s ≤ exp (d * Meet.depth a D s)) ∧
        ∀ m, ∀ᶠ s in l, (t D s).Observed (H s).law (evaluation (u s) m) m (F s))
    (hp : ∀ᶠ D in atTop, ∀ j, ∀ᶠ s in l, Meet.term (p D) j y s = (t D s).term j)
    (R : ℕ) :
    ∀ᶠ D in atTop, ∀ᶠ m in atTop,
      (fun s => Meet.jet (p D) m y s - z s) =O[l] fun s => a s ^ R := by
  subst a
  have hpos := hs.positive hw hM
  refine Meet.Marker.ordinary (L := L) (B := B) (K := K) ?_ hc hs hw hM hp R
  filter_upwards [h] with D hD
  obtain ⟨hl, hr, h₀, hi, H, u, k, b, F, d, hobs, hm, hv, hz, hd, hf, ho⟩ := hD
  exact marker hpos (hobs.expansion hpos hm hv hz) hb hk hl hr h₀ hi hd hf ho

/-- Compare two actual expansions. The term in the target variable is
taken after truncating the source at total degree m. No convergence
radius or high moment of a full likelihood ratio is assumed. -/
theorem Change.Joint.directional {v : ι → Change} {H : ι → History}
    {u : ∀ s, Thread.Path (H s)} {k b D : ℕ} {F : ι → ℝ}
    (h : Change.Joint l a H u v k b D L B c F) (ha : Meet.PositiveScale l a)
    (p q : ι → FormalMultilinearSeries ℝ E ℝ) (x y : ι → E)
    (hp : ∀ j, ∀ᶠ s in l,
      coeff j (v s).atSource = coeff j (along (p s) (x s) (y s)))
    (hq : ∀ᶠ s in l, coeff k (v s).atTarget = Meet.term q k y s) (R : ℕ) :
    ∀ᶠ m in atTop, (fun s => Meet.term q k y s -
      ((p s).changeOriginSeries k).partialSum (m+1-k) (x s) (fun _ => y s))
      =O[l] fun s => a s ^ R := by
  filter_upwards [(h.window ha).directional ha p x y hp R] with m hm
  exact hm.congr' (hq.mono fun _ hs => congrArg (fun w => w - _) hs) EventuallyEq.rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet
