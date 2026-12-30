module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Symmetry.Range
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Symmetry.Range

/-! Shell integrals of the insertion next to a neutral label are neutral for every radial
cutoff, and neutral rows determine their coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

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

open UniqueCFT.Rigidity.Arc (RealJet inducedGroup inducedSpace)

attribute [local instance] jetGroup jetSpace

open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Rigidity.Profile (Vector Cutoff site radialCut)
open UniqueCFT.Rigidity.Ward (annulus)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label neutral)

/-- A cutoff that stays symmetric after every dilation. -/
def Round (v : Model Q Δ m A) (χ : Vector → ℝ) : Prop := ∀ c : ℝ, Symmetric v (fun x => χ (c • x))

theorem radial_round (v : Model Q Δ m A) : Round v radialCut := by
  intro c g k y
  have h : ∀ i, ((v.U.site g y i:ℤ):ℝ)^2 = ((y ((g.1⁻¹).perm i):ℤ):ℝ)^2 := by
    intro i
    rw [v.sites g]
    change (((g.1⁻¹).pull Neg.neg y i:ℤ):ℝ)^2 = _
    simp only [Recovery.Letter.Restart.Symmetry.Signed.pull,Recovery.Letter.Restart.Symmetry.Signed.twist]
    split
    · rw [Int.cast_neg,neg_sq]
    · rfl
  simp only [radialCut]
  congr 2
  change ∑ i, (c*(((v.U.site g y i:ℤ):ℝ)/b^k))^2 = ∑ i, (c*((y i:ℝ)/b^k))^2
  rw [← Equiv.sum_comp ((g.1⁻¹).perm) fun i => (c*((y i:ℝ)/b^k))^2]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow,div_pow,h,mul_pow,div_pow]

variable {a M} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

theorem leg_range (hu : Moves a M w ψ u) (h : Available s) {ν : Collision.State}
    {S₀ : LatticeFamily} {f : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    (hs : Round v χ) {γ : Fin r → Fin r → Jet ℂ n} (hγ : Slope p w ψ u χ γ) (t : ℝ) :
    ∃ G : Fin r → Fin r → Jet ℂ n, ∀ {T : ℝ} (V : Spectrum s T) (j : Band.EnergyIndex v T 3) (i : Fin r),
      annulus χ (legJet p w ψ u V j (neutral p w i)) t =
        ∑ q, (lower a M ψ (V.entry a M j ((neutral p w q).input 0))).val*G q i := by
  have hb := Smooth.base_one v
  let c := Real.exp (-t)
  have hc : 0 < c := Real.exp_pos _
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt c hb
  have hbd : (0:ℝ) < b^d := by positivity
  let l := c/b^d
  have hl : 0 < l := by positivity
  have hl₁ : l ≤ 1 := (div_le_one hbd).mpr hd.le
  let χ' (x : Vector) := χ (l • x)
  have hχ' : Cutoff χ' (ρ/l) := by
    have hn (x : Vector) : ‖l • x‖ = l*‖x‖ := norm_smul_of_nonneg hl.le x
    refine ⟨?_,?_,fun x hx => ?_,fun x hx => ?_⟩
    · exact (one_le_div hl).mpr (hl₁.trans hχ.radius)
    · exact hχ.smooth.comp (contDiff_const_smul l)
    · refine hχ.one _ ?_
      rw [hn]
      exact (mul_le_mul hl₁ hx (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    · refine hχ.zero _ ?_
      rw [hn,mul_comm]
      exact (div_lt_iff₀ hl).mp hx
  obtain ⟨γ',hγ'⟩ := exists_slope p hu h hν hS hf hQ hχ' (hs l)
  refine ⟨fun q i => slotMatrix w ψ γ' d q i-slotMatrix w ψ γ 0 q i,fun V j i => ?_⟩
  have hi : Inner v := V.inside.low V.cutoff
  have h₁ := shift_limit p hu hi V hχ' (hγ' V) d j i
  have h₂ := (shift_limit p hu hi V hχ (hγ V) 0 j i).shift d
  rw [neutral_transport p h V γ' d j i] at h₁
  rw [neutral_transport p h V γ 0 j i] at h₂
  have he : annulus χ (legJet p w ψ u V j (neutral p w i)) t =
      ∫ x, (χ' (b^d • x)-χ x) • legJet p w ψ u V j (neutral p w i) x := by
    refine MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)
    have h₃ : l • b^d • x = c • x := by rw [smul_smul,div_mul_cancel₀ _ hbd.ne']
    change (χ (c • x)-χ x) • _ = (χ (l • b^d • x)-χ x) • _
    rw [h₃]
  rw [he]
  refine (shell_value p hu h hχ' hχ V j (neutral p w i) d).unique ?_
  intro ℓ
  simp only [mul_sub,sum_sub_distrib]
  rw [map_sub]
  exact ((h₁ ℓ).sub (h₂ ℓ)).congr fun k => (map_sub ℓ _ _).symm

/-- A column is zero when its neutral rows vanish. -/
theorem neutral_injective (h : Available s) (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (V : Spectrum s 3) {c : Fin r → Jet ℂ n}
    (hc : ∀ j : Band.EnergyIndex v 3 3, ∑ q, (φ (V.entry a M j ((neutral p w q).input 0))).val*c q = 0) :
    c = 0 := by
  let Φ := Pair.jetRead a M φ
  let E : Matrix (EnergyIndex v 3) (Fin r) (Jet ℂ n) := Matrix.of fun i k => Φ (a.eval M (p.row i (w.centered k)))
  have hr (f : R) : Jet.constant ℂ n (Φ (a.eval M f)) = ((constantCoeff f:ℝ):ℂ) := by
    change Jet.constant ℂ n (φ (a.eval M f)).val = _
    rw [Letter.Period.constant_project a.experiment.zero,Pair.residue_eval]
  have hE (j k) : Jet.constant ℂ n ((E.transpose*E) j k) = if j = k then 1 else 0 := by
    have h := Projection.centered_gram p w j k
    rw [Matrix.mul_apply,map_sum]
    calc
      _ = ∑ i, ((constantCoeff (p.row i (w.centered j))*constantCoeff (p.row i (w.centered k)):ℝ):ℂ) := by
        refine sum_congr rfl fun i _ => ?_
        rw [map_mul,Matrix.transpose_apply]
        change Jet.constant ℂ n (Φ _)*Jet.constant ℂ n (Φ _) = _
        rw [hr,hr,Complex.ofReal_mul]
      _ = _ := by rw [← Complex.ofReal_sum,h]; split <;> simp
  have hX : IsUnit (E.transpose*E).det := by
    have h₂ : (Jet.constant ℂ n).toRingHom.mapMatrix (E.transpose*E) = 1 := by
      ext j k
      rw [Matrix.one_apply]
      exact hE j k
    have h₃ := RingHom.map_det (Jet.constant ℂ n).toRingHom (E.transpose*E)
    rw [h₂,Matrix.det_one] at h₃
    exact Jet.isUnit_iff.mpr (by
      change Jet.constant ℂ n (E.transpose*E).det ≠ 0
      rw [show Jet.constant ℂ n (E.transpose*E).det = 1 from h₃]
      exact one_ne_zero)
  have hz : E.mulVec c = 0 := by
    funext i
    let d (j : Band.EnergyIndex v 3 3) : B := a.eval M (p.row i ((V.layer 3).column j))
    have hd (x : Test) : a.eval M (p.row i x) = ∑ j, d j*V.entry a M j x :=
      (V.dual 3).compatible (a.eval M) (a.eval_tail M) le_rfl le_rfl V.outside V.inside
        (Band.lowRows p) i x
    change ∑ k, Φ (a.eval M (p.row i (w.centered k)))*c k = 0
    simp only [hd,map_sum,map_mul,sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    have h₁ := congrArg (Φ (d j)*·) (hc j)
    simp only [Smooth.neutral_entry a M p w h V] at h₁
    rw [mul_zero,mul_sum] at h₁
    rw [← h₁]
    exact sum_congr rfl fun k _ => mul_assoc _ _ _
  have h₁ : (E.transpose*E).mulVec c = 0 := by rw [← Matrix.mulVec_mulVec,hz,Matrix.mulVec_zero]
  have h₂ := congrArg ((E.transpose*E)⁻¹.mulVec) h₁
  rwa [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hX,Matrix.one_mulVec,Matrix.mulVec_zero] at h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
