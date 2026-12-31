module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Expression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Power.Root

/-! The independent reference uses the positive square root at the
actual mass. Its normalized formal branch is the same one obtained by
multiplying by the stationary inverse root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

section

open PowerSeries Terminal Selection.Valuation
open UniqueCFT.Rigidity.Arc (complexSeries)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read evaluate evaluate_val arc_read)

variable {ι : Type} {k : ℕ}

def arcMap (a : Terminal.Arc ι) : MvPowerSeries ι ℝ →+* PowerSeries ℂ :=
  a.toRingHom.comp (complexSeries ι).toRingHom

theorem arcMap_const (a : Terminal.Arc ι) (x : ℝ) :
    arcMap a (algebraMap ℝ _ x) = C (x:ℂ) := by
  change a (MvPowerSeries.map (algebraMap ℝ ℂ) (MvPowerSeries.C x)) = _
  rw [MvPowerSeries.map_C]
  exact a.commutes _

def reduce (F : ι → MvPowerSeries ι ℝ) (k : ℕ) :
    MvPowerSeries ι ℝ →ₐ[ℝ] Letter.Period.Separated.Quotient F k :=
  (Letter.Period.Separated.project F k).comp (read F k)

variable {F : ι → MvPowerSeries ι ℝ} {a : Terminal.Arc ι}

theorem reduce_eq (ha : IsLocalHom a) (hk : ∀ i, ∀ j ≤ k, coeff j (a (complexSeries ι (F i))) = 0)
    {p q : MvPowerSeries ι ℝ} (he : reduce F k p = reduce F k q) :
    reduction k (arcMap a p) = reduction k (arcMap a q) := by
  let φ := (readJet k).comp a
  have hl : IsLocalHom φ := by
    have := readJet_local k
    exact ⟨fun x hx => isUnit_of_map_unit a x (isUnit_of_map_unit (readJet k) _ hx)⟩
  have hf (i : ι) : φ (complexSeries ι (F i)) = 0 := (reduction_zero _ _).mpr (hk i)
  let ψ := evaluate F k φ le_rfl hl hf
  have hx (w : MvPowerSeries ι ℝ) :
      (Letter.Period.Separated.evaluate le_rfl ψ (reduce F k w)).val = reduction k (arcMap a w) := by
    rw [reduce,AlgHom.comp_apply,Letter.Period.Separated.evaluate_project,
      show ψ = evaluate F k φ le_rfl hl hf from rfl,evaluate_val,arc_read]
    rfl
  rw [← hx,← hx,he]

theorem right_project {κ : Type} [Fintype κ] [DecidableEq κ]
    (ha : IsLocalHom a) (hk : ∀ i, ∀ j ≤ k, coeff j (a (complexSeries ι (F i))) = 0)
    {B V : Matrix κ κ (MvPowerSeries ι ℝ)} (he : B.map (reduce F k) * V.map (reduce F k) = 1) :
    Tracks.Right k (B.map (arcMap a)) (V.map (arcMap a)) := by
  rw [← Matrix.map_mul] at he
  intro i j n hn
  have h : reduce F k ((B * V) i j) =
      reduce F k ((1 : Matrix κ κ (MvPowerSeries ι ℝ)) i j) := by
    change ((B * V).map (reduce F k)) i j = _
    rw [he,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  have eq := Selection.Linear.same_coeff (reduce_eq ha hk h) hn
  rw [← Matrix.map_mul,Matrix.map_apply]
  refine eq.trans ?_
  rw [Matrix.one_apply,Matrix.one_apply]
  split <;> simp

end

open Finset Filter PowerSeries WordJet
open Letter.Period.Magnetic.Short.Power (inverseRoot inverseRoot_at normalized)
open scoped Topology Classical

variable {σ : Type*} {A X ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter σ} {b : Module.Basis ι ℝ X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}
    {v : FormalMultilinearSeries ℝ ℝ X} {a : Terminal.Arc ι}
    {U : ℤ → Reference.Expansion σ A X}
    {S : Finset Site}

local notation "R" => MvPowerSeries ι ℝ

def scalar (q : Letter.Pattern A → R) (f : (↥S → A) → ℝ) : R :=
  ∑ w, algebraMap ℝ R (f w) * q ⟨S,w⟩

omit [Fintype ι] [DecidableEq ι] in
theorem scalar_map (a : Terminal.Arc ι) (q : Letter.Pattern A → R)
    (f : (↥S → A) → ℝ) : arcMap a (scalar q f) = target a q f := by
  simp only [scalar,map_sum,map_mul,arcMap_const]
  rfl

omit [DecidableEq ι] in
theorem arcMap_zero (ha : IsLocalHom a) (q : R) :
    coeff 0 (arcMap a q) = Complex.ofReal (MvPowerSeries.constantCoeff q) := by
  change coeff 0 (a (UniqueCFT.Rigidity.Arc.complexSeries ι q)) = _
  rw [coeff_zero_eq_constantCoeff_apply,Residue.Fixed.constant ha]
  rfl

def rootAt (q : R) : R := q * inverseRoot q

omit [Fintype ι] [DecidableEq ι] in
theorem rootAt_square {q : R} (hq : MvPowerSeries.constantCoeff q = 1) :
    rootAt q * rootAt q = q := by
  have he := normalized q (by rw [hq]; exact zero_lt_one)
  rw [sq] at he
  unfold rootAt
  calc
    _ = q * (inverseRoot q * inverseRoot q * q) := by ac_rfl
    _ = q := by rw [he,mul_one]

namespace Panel

variable (T : Panel A) (q : Letter.Pattern A → MvPowerSeries ι ℝ)

def mass (f : T.Test) : ℝ := MvPowerSeries.constantCoeff (scalar q f)

def factor (f : T.Test) : R := algebraMap ℝ R (T.mass q f)⁻¹ * scalar q f

omit [Fintype ι] [DecidableEq ι] in
theorem factor_zero (f : T.Test) (hf : 0 < T.mass q f) :
    MvPowerSeries.constantCoeff (T.factor q f) = 1 := by
  rw [factor,map_mul,← MvPowerSeries.c_eq_algebraMap,MvPowerSeries.constantCoeff_C]
  exact inv_mul_cancel₀ hf.ne'

def root (i : T.I) : R := rootAt (T.factor q (T.pair i))

omit [DecidableEq ι] in
theorem branch (ha : IsLocalHom a) (hu : T.Positive (T.mass q)) (k : ℕ) :
    T.Root k (T.mass q) (target a q) (fun i => arcMap a (T.root q i)) := by
  intro i _
  have he := T.factor_zero q (T.pair i) (hu.pair i)
  constructor
  · rw [arcMap_zero ha,root,rootAt,map_mul,inverseRoot_at _ he,he,one_mul,Complex.ofReal_one]
  intro j _
  rw [← map_mul,root,rootAt_square he,factor,map_mul,arcMap_const,scalar_map]

theorem stationary (h : Selection.Layer.Word.Limits l b U p) (hv : v 0 = 0)
    (ha : IsLocalHom a) (hr : Residue.Fixed.Represents a (Residue.Fixed.chart b v))
    (j : ℤ) (hu : T.Positive (T.mass (p j))) (k : ℕ) :
    Tracks l k (fun s => path v (T.series (test U s j)))
      (T.result (T.mass (p j)) (target a (p j)) (fun i => arcMap a (T.root (p j) i))) :=
  T.limit h hv ha hr j hu (fun t => by rw [← scalar_map,arcMap_zero ha]; rfl)
    (T.branch (p j) ha hu k)

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
