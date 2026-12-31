module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Level

/-! The magnetic leg has a unique resonant output at its own dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis

open Selection.Return.Local Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

local notation "I₀" => (Fin r ⊕ Fin 2)

open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace

open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (pairAt Channels)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label separated neutral insertionScale insertionCorrection outputKernel Grid.snap pairSite)
open Pair (multiplySeries)

local notation "β" => ((width m:ℝ)^(3:ℝ))


open Short.Spin (Seed label Prepared)
variable {a M} {T e : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n} {α : ℝ}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {V : Spectrum s 3} {f : Seed v} {t : MvPowerSeries (Fin r) ℝ}

abbrev SpectrumLevel (v : Model Q Δ m A) (T : ℝ) :=
  {e : ℝ // e ∈ insert Δ (Band.levels v T)}

abbrev resonance (v : Model Q Δ m A) (T : ℝ) : SpectrumLevel v T := ⟨Δ,mem_insert_self _ _⟩

def table (w : Letter.Period.Neutral s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (V : Spectrum s 3) (f : Seed v)
    (L : Spectrum s T) (e : ℝ) (x : Vector) : LevelTable v 2 n T e :=
  fun l j => legJet p w ψ u L j (label V f l) x

def correction (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)) (t : R) :=
  Pair.jetRead a M (lower a M ψ) (a.eval M (C (b^(-Δ)) * t⁻¹))

def step (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)) (t : R)
    (L : Spectrum s T) (e : ℝ) : Module.End ℝ (Matrix (Fin 2) (Band.EnergyIndex v T e) (Jet ℂ n)) where
  toFun X := ((β*b^Δ)*b^(-e)) • ((Matrix.scalar (Fin 2) (correction ψ t))*X*
    ((Matrix.of fun i j => Pair.jetRead a M (lower a M ψ) (a.eval M ((L.layer e).unipotent i j)))ᵀ))
  map_add' X Y := by rw [Matrix.mul_add,Matrix.add_mul,smul_add]
  map_smul' t X := by rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm]; rfl

theorem step_order (ht : constantCoeff t = b^(-Δ)) (L : Spectrum s T) (e : ℝ) : ∃ k,
    (step ψ t L e-((β*b^Δ)*b^(-e)) • 1)^k = 0 := by
  let Φ := Pair.jetRead a M (lower a M ψ)
  have hr (f : R) : Jet.constant ℂ n (Φ (a.eval M f)) = ((constantCoeff f:ℝ):ℂ) := by
    change Jet.constant ℂ n (lower a M ψ (a.eval M f)).val = _
    rw [Letter.Period.constant_project a.experiment.zero,Pair.residue_eval]
  let K := Matrix.scalar (Fin 2) (correction ψ t)
  let U : Matrix (Band.EnergyIndex v T e) (Band.EnergyIndex v T e) (Jet ℂ n) :=
    Matrix.of fun i j => Φ (a.eval M ((L.layer e).unipotent i j))
  refine two_sided (A := K-1) (D := Uᵀ-1) (fun i j => ?_) (fun i j => ?_) fun X => ?_
  · have h : Jet.constant ℂ n (correction ψ t) = 1 := by
      refine (hr _).trans ?_
      rw [map_mul,constantCoeff_C,constantCoeff_inv,ht,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos (zero_lt_one.trans (Smooth.base_one v)) _).ne',
        Complex.ofReal_one]
    simp only [K,Matrix.sub_apply,Matrix.one_apply,Matrix.scalar_apply,Matrix.diagonal_apply]
    split <;> simp only [map_sub,h,map_one,map_zero,sub_self]
  · have h : constantCoeff ((L.layer e).unipotent j i) =
        (1 : Matrix (Band.EnergyIndex v T e) (Band.EnergyIndex v T e) ℝ) j i := by
      rw [Band.Frame.unipotent,Matrix.add_apply,map_add,(L.layer e).zero,add_zero,Matrix.one_apply,
        Matrix.one_apply]
      split
      · exact map_one _
      · exact map_zero _
    change Jet.constant ℂ n (Φ (a.eval M ((L.layer e).unipotent j i))-
      (1 : Matrix (Band.EnergyIndex v T e) (Band.EnergyIndex v T e) (Jet ℂ n)) i j) = 0
    rw [map_sub,hr,h,Matrix.one_apply,Matrix.one_apply]
    by_cases hij : i = j
    · simp only [hij,ite_true,Complex.ofReal_one,map_one,sub_self]
    · simp only [hij,Ne.symm hij,ite_false,Complex.ofReal_zero,map_zero,sub_self]
  · rw [add_sub_cancel,add_sub_cancel]
    rfl


def channels (hu : Moves a M w ψ u) (hp : Prepared a V f t α) (L : Spectrum s T) :
    Channels (resonance v T) fun (e : SpectrumLevel v T) => table p w ψ u V f L e.1 where
  r := b⁻¹
  ratio := ⟨inv_pos.mpr (zero_lt_one.trans (Smooth.base_one v)),inv_lt_one_of_one_lt₀ (Smooth.base_one v)⟩
  T e := LinearMap.toContinuousLinearMap (step ψ t L e.1)
  q e := (β*b^Δ)*b^(-e.1)
  m e := (step_order (ψ := ψ) hp.base L e.1).choose
  scale e x hx := by
    have hb := zero_lt_one.trans (Smooth.base_one v)
    have ht : constantCoeff t ≠ 0 := by
      rw [hp.base]
      exact (Real.rpow_pos_of_pos hb _).ne'
    let Φ := Pair.jetRead a M (lower a M ψ)
    have h₀ : correction ψ t = b^(-Δ) • Φ (a.eval M t⁻¹) := by
      change Φ (a.eval M (C (b^(-Δ)) * t⁻¹)) = _
      rw [map_mul,show a.eval M (C (b^(-Δ))) = algebraMap ℝ B (b^(-Δ)) from
        (a.eval M).commutes _,← Algebra.smul_def,map_smul]
    funext l i
    have ha := Short.Spin.advances a M V f hp.available (hp.lower.trans hp.upper)
      (a.eval M t) l (hp.step M l)
    refine (leg_scale p ha ht hu hp.available L i hx).trans ?_
    change _ = ((β*b^Δ)*b^(-e.1)) • (((Matrix.scalar (Fin 2) (correction ψ t))*
      Matrix.of (table p w ψ u V f L e.1 x)*
      ((Matrix.of fun i j => Φ (a.eval M ((L.layer e.1).unipotent i j)))ᵀ)) l i)
    rw [Matrix.mul_apply,smul_sum,smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.scalar_apply,Matrix.diagonal_apply,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,
      Matrix.transpose_apply,Matrix.of_apply,h₀,smul_mul_assoc,smul_smul]
    rw [show β*b^Δ*b^(-e.1)*b^(-Δ) = β*b^(-e.1) by
      rw [mul_right_comm _ (b^(-e.1)),mul_assoc β,Real.rpow_neg hb.le,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hb _).ne',mul_one]]
    rfl
  order e := by
    let F := step ψ t L e.1
    let c := (β*b^Δ)*b^(-e.1)
    have h₁ (k : ℕ) (X : LevelTable v 2 n T e.1) :
        ((LinearMap.toContinuousLinearMap F-c • 1)^k) X = ((F-c • 1)^k) X := by
      induction k generalizing X with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ (LinearMap.toContinuousLinearMap F-c • 1) k,pow_succ (F-c • 1) k]
        exact ih _
    refine ContinuousLinearMap.ext fun X => ?_
    exact (h₁ _ X).trans (LinearMap.congr_fun (step_order (ψ := ψ) hp.base L e.1).choose_spec X)
  critical e := by
    have hb := Smooth.base_one v
    have hb₀ := zero_lt_one.trans hb
    have h₁ : (b⁻¹)^3*((β*b^Δ)*b^(-e.1)) = b^(Δ-e.1) := by
      rw [show (b⁻¹)^3 = b^(-(3:ℝ)) by rw [Real.rpow_neg hb₀.le,inv_pow]; norm_cast,
        ← Real.rpow_add hb₀,← Real.rpow_add hb₀,← Real.rpow_add hb₀]
      congr 1
      ring
    rw [h₁]
    constructor
    · intro h₂
      have h₃ : Δ-e.1 = 0 := (Real.rpow_right_inj hb₀ hb.ne').mp (h₂.trans (Real.rpow_zero _).symm)
      exact Subtype.ext (by change e.1 = Δ; linarith)
    · rintro rfl
      change b^(Δ-Δ) = 1
      rw [sub_self,Real.rpow_zero]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis
end
