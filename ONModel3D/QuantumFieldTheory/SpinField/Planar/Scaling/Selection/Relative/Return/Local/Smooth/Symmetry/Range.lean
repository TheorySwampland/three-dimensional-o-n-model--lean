module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Symmetry.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Pair.Arc
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Calibration
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Neutral

/-! Invariant readings at energy three are combinations of the neutral ones. In the
jets of an arc this follows from the real statement, because the obstruction
is fixed by a matrix with nilpotent entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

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
open scoped Classical Topology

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

open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Low (Outer Inner)
open UniqueCFT.Rigidity.Arc (RealJet)
open scoped RealInnerProductSpace

section Algebra

variable {n : ℕ} {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

private theorem jet_nilpotent {x : Jet ℂ n} (h : Jet.constant ℂ n x = 0) : x^(n+1) = 0 := by
  have hx : x ∈ RingHom.ker (Jet.constant ℂ n).toRingHom := h
  have := Ideal.pow_mem_pow hx (n+1)
  rwa [Jet.constant_nil,Ideal.mem_bot] at this

theorem range_of_fixed {E : Matrix I K (Jet ℂ n)} {Z : Matrix I I (Jet ℂ n)}
    (hE : ∀ j k, Jet.constant ℂ n ((E.transpose*E) j k) = if j = k then 1 else 0) (hZ : Z*E = E)
    {c : Matrix K I ℂ} (hc : ∀ i j, Jet.constant ℂ n (Z i j) = ∑ k, Jet.constant ℂ n (E i k)*c k j)
    {ξ : I → Jet ℂ n} (hξ : Z.mulVec ξ = ξ) : ∃ γ : K → Jet ℂ n, ξ = E.mulVec γ := by
  classical
  let X := E.transpose*E
  have hX : IsUnit X.det := by
    have h₁ : Jet.constant ℂ n X.det = 1 := by
      have h₂ : (Jet.constant ℂ n).toRingHom.mapMatrix X = 1 := by
        ext j k
        rw [Matrix.one_apply]
        exact hE j k
      have h₃ := RingHom.map_det (Jet.constant ℂ n).toRingHom X
      rw [h₂,Matrix.det_one] at h₃
      exact h₃
    have h₂ : IsNilpotent (X.det-1) := ⟨n+1,jet_nilpotent (by rw [map_sub,h₁,map_one,sub_self])⟩
    have h₃ := h₂.isUnit_one_add
    rwa [add_sub_cancel] at h₃
  let W := X⁻¹
  have hW : W*X = 1 := X.nonsing_inv_mul hX
  let P := E*W*E.transpose
  have hP : P*E = E := by
    change E*W*E.transpose*E = E
    rw [Matrix.mul_assoc,Matrix.mul_assoc,hW,Matrix.mul_one]
  let A := (1-P)*Z
  have hA (i j) : Jet.constant ℂ n (A i j) = 0 := by
    let f := (Jet.constant ℂ n).toRingHom
    have h₁ : f.mapMatrix Z = (E.map f)*c := by
      ext i j
      rw [Matrix.mul_apply]
      exact hc i j
    have h₂ : ((1-P)*E).map f = (f.mapMatrix (1-P))*(E.map f) := Matrix.map_mul
    have h₃ : f.mapMatrix A = 0 := by
      rw [map_mul,h₁,← Matrix.mul_assoc,← h₂,Matrix.sub_mul,Matrix.one_mul,hP,sub_self]
      ext i j
      simp [Matrix.mul_apply]
    exact congrFun (congrFun h₃ i) j
  let ζ := (1-P).mulVec ξ
  have hζ : A.mulVec ζ = ζ := by
    change ((1-P)*Z).mulVec ((1-P).mulVec ξ) = (1-P).mulVec ξ
    have h₁ : ((1-P)*Z)*P = 0 := by
      have h₂ : Z*P = P := by
        change Z*(E*W*E.transpose) = _
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hZ]
      have h₃ : P*P = P := by
        change P*(E*W*E.transpose) = P
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hP]
      rw [Matrix.mul_assoc,h₂,Matrix.sub_mul,Matrix.one_mul,h₃,sub_self]
    rw [Matrix.mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,h₁,sub_zero,← Matrix.mulVec_mulVec,hξ]
  have hp (k : ℕ) (i : I) : (Jet.t ℂ n)^k ∣ ζ i := by
    induction k generalizing i with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      have hi : ζ i = ∑ j, A i j * ζ j := congrFun hζ.symm i
      have ht : (Jet.t ℂ n)^(k+1) = Jet.t ℂ n*(Jet.t ℂ n)^k := pow_succ' _ _
      rw [hi,ht]
      exact Finset.dvd_sum fun j _ => mul_dvd_mul (Jet.constant_dvd.mp (hA i j)) (ih j)
  have hz : ζ = 0 := funext fun i => by
    have := hp (n+1) i
    rwa [Jet.t_nil,zero_dvd_iff] at this
  refine ⟨(W*E.transpose).mulVec ξ,?_⟩
  rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc]
  have h₁ : (1-P).mulVec ξ = 0 := hz
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,sub_eq_zero] at h₁
  exact h₁

end Algebra

variable {he : Outer v} {z : Level s he 3} (p : Projection z) (w : Letter.Period.Neutral s)

/-- The matrix of a symmetry in the layer of energy three. -/
def layerTurn (g : Group3) (i j : EnergyIndex v 3) : B := a.eval M (p.row i (turn v r g (z.column j)))

theorem layer_turn (V : Spectrum s 3) (g : Group3) (i : EnergyIndex v 3) (x : Test) :
    a.eval M (p.row i (turn v r g x)) = ∑ j, layerTurn a M p g i j * a.eval M (p.row j x) := by
  refine (Band.lowRows p).factor (a.eval M) (a.eval_tail M) le_rfl le_rfl V.outside V.inside
    (fun i : EnergyIndex v 3 => (p.row i).comp (turn v r g)) z.increment z.zero ?_ i x
  intro i x
  have h : turn v r g (rescale s 3 x) = rescale s 3 (turn v r g x) := by
    rw [rescale,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,turn_posterior]
  rw [LinearMap.comp_apply,h,p.motion]
  simp only [map_add,map_sum,map_mul]
  rfl

private theorem average_real (x : regular v.fixed) : ∃ c : Fin r → ℝ, ∀ i : EnergyIndex v 3,
    energyReadings he (v.U.reynolds v.fixed x) i =
      ∑ k, c k * ⟪s.vector k,modeVector v i.val⟫ := by
  refine ⟨fun k => (s.reading k).column (v.U.C v.estimates x),fun i => ?_⟩
  have h := Projection.symmetric_read (s := s) (he := he) (v.U.C v.estimates x) i
  rw [← h,v.U.project,map_sub,map_smul]
  have h₀ : energyReadings (d := 3) he (Meet.Restart.Layer.unitTest v.estimates) i = 0 := by
    have hd : 0 < modeDegree v i.val := by rw [i.property]; norm_num
    exact (observe_mode he i.val).some.constant hd
  change energyReadings he _ i = energyReadings he _ i - _ * energyReadings he _ i
  rw [h₀,mul_zero,sub_zero]

/-- Invariant readings at energy three come from the neutral insertions. -/
theorem invariant_range (V : Spectrum s 3) {n : ℕ} (φ : B →ₐ[ℝ] RealJet n)
    {ξ : EnergyIndex v 3 → Jet ℂ n}
    (hξ : ∀ g i, ∑ j, (φ (layerTurn a M p g i j)).val * ξ j = ξ i) :
    ∃ γ : Fin r → Jet ℂ n, ∀ i, ξ i = ∑ k, (φ (a.eval M (p.row i (w.centered k)))).val * γ k := by
  let Φ := Pair.jetRead a M φ
  let E : Matrix (EnergyIndex v 3) (Fin r) (Jet ℂ n) := Matrix.of fun i k => Φ (a.eval M (p.row i (w.centered k)))
  let c₀ : ℝ := (Fintype.card Group3:ℝ)⁻¹
  let Z : Matrix (EnergyIndex v 3) (EnergyIndex v 3) (Jet ℂ n) :=
    Matrix.of fun i j => c₀ • ∑ g, Φ (layerTurn a M p g i j)
  have hr (f : R) : Jet.constant ℂ n (Φ (a.eval M f)) = ((constantCoeff f:ℝ):ℂ) := by
    change Jet.constant ℂ n (φ (a.eval M f)).val = _
    rw [Letter.Period.constant_project a.experiment.zero,Pair.residue_eval]
  have hcard (x : Jet ℂ n) : c₀ • ∑ _g : Group3, x = x := by
    rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]
  have hE (j k) : Jet.constant ℂ n ((E.transpose*E) j k) = if j = k then 1 else 0 := by
    have h := Projection.centered_gram p w j k
    rw [Matrix.mul_apply,map_sum]
    calc
      _ = ∑ i, ((constantCoeff (p.row i (w.centered j)) * constantCoeff (p.row i (w.centered k)):ℝ):ℂ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [map_mul,Matrix.transpose_apply]
        change Jet.constant ℂ n (Φ _)*Jet.constant ℂ n (Φ _) = _
        rw [hr,hr,Complex.ofReal_mul]
      _ = _ := by rw [← Complex.ofReal_sum,h]; split <;> simp
  have hZ : Z*E = E := by
    ext i k
    rw [Matrix.mul_apply]
    change ∑ j, (c₀ • ∑ g, Φ (layerTurn a M p g i j)) * Φ (a.eval M (p.row j (w.centered k))) =
      Φ (a.eval M (p.row i (w.centered k)))
    simp only [smul_mul_assoc,sum_mul,← smul_sum]
    rw [sum_comm]
    have hg (g : Group3) : ∑ j, Φ (layerTurn a M p g i j) * Φ (a.eval M (p.row j (w.centered k))) =
        Φ (a.eval M (p.row i (w.centered k))) := by
      simp only [← map_mul,← map_sum]
      rw [← layer_turn a M p V,turn_centered]
    simp only [hg]
    exact hcard _
  choose c hc using fun j => average_real (s := s) (he := he) (term 0 (z.column j))
  have hreal (i j) : Jet.constant ℂ n (Z i j) = ∑ k, Jet.constant ℂ n (E i k)*(c j k:ℂ) := by
    have h₁ : constantCoeff (p.row i (∑ g, turn v r g (z.column j))) =
        ∑ g, constantCoeff (p.row i (turn v r g (z.column j))) := by rw [map_sum,map_sum]
    have h₂ : c₀*∑ g, constantCoeff (p.row i (turn v r g (z.column j))) =
        ∑ k, constantCoeff (p.row i (w.centered k))*c j k := by
      rw [← h₁,p.base,map_sum]
      simp only [turn,term_linear]
      have h₃ := hc j i
      rw [v.U.reynolds_apply,map_smul] at h₃
      refine h₃.trans (sum_congr rfl fun k _ => ?_)
      rw [Projection.centered_base,mul_comm]
    have h₃ : Jet.constant ℂ n (Z i j) = ((c₀*∑ g, constantCoeff (p.row i (turn v r g (z.column j))):ℝ):ℂ) := by
      have hs (x : Jet ℂ n) : Jet.constant ℂ n (c₀ • x) = (c₀:ℂ)*Jet.constant ℂ n x := by
        rw [← algebraMap_smul ℂ c₀ x,map_smul]
        rfl
      change Jet.constant ℂ n (c₀ • ∑ g, Φ (layerTurn a M p g i j)) = _
      rw [hs,map_sum,Complex.ofReal_mul,Complex.ofReal_sum]
      exact congrArg _ (sum_congr rfl fun g _ => hr _)
    rw [h₃,h₂,Complex.ofReal_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul]
    exact congrArg (·*_) (hr _).symm
  have hfix : Z.mulVec ξ = ξ := by
    funext i
    change ∑ j, (c₀ • ∑ g, Φ (layerTurn a M p g i j)) * ξ j = ξ i
    simp only [smul_mul_assoc,sum_mul,← smul_sum]
    rw [sum_comm]
    have hg (g : Group3) : ∑ j, Φ (layerTurn a M p g i j) * ξ j = ξ i := hξ g i
    simp only [hg]
    exact hcard _
  obtain ⟨γ,hγ⟩ := range_of_fixed hE hZ (c := Matrix.of fun k j => (c j k:ℂ)) hreal hfix
  exact ⟨γ,fun i => congrFun hγ i⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
