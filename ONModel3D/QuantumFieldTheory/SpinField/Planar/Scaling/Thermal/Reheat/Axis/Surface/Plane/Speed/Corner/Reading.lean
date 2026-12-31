module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Discrete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Axial.Fixed

/-! Normalize both corner readings and recover the analytic sample on
each thermal row from the two axial measurements. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


open UniqueCFT.Entropy
open Light.Frequency (displacedSample)
open Recovery.Plane.Sheet.Mirror (OnSide)
open Mirror.Assembly (tested_fixed)
open Lower.Symmetry (Flip)
open Lower.Corner (along RecoveryOn Table Reads ticks ticks_eq)
open Surface.Plane.Speed.Symmetry (flip flip_apply)
open Ultra
open Light.Plane (rowOn)
open Lower.Crossing (R₀)
open Surface.Plane.Speed.Crossing (wholeSample)

private theorem flip_smul (β : Band) (z : ℂ) (P : Whole β →L[ℂ] Whole β) :
    flip β (z • P) = z • flip β P := by
  ext x : 1
  simp only [flip_apply, smul_apply, map_smul]

private theorem carried_zero (β : Band) (P : Whole β →L[ℂ] Whole β) :
    carried β P 0 0 = P := by
  simp [carried, along]

theorem normalized (β : Band) {a b d p η t γ C : ℝ} {N : ℕ}
    {m n u v : ℤ} (h : Full β p η) (hη : 0 < η) (hN : 0 < N)
    (hm : m ≤ n) (hn : 2*a*(N : ℝ) ≤ ((n-m).toNat : ℝ))
    (hu : u ≤ v) (hv : 2*b*(N : ℝ) ≤ ((v-u).toNat : ℝ))
    (hrec : RecoveryOn a b d p η t γ C N) {x y : Whole β} (hx : Both β m u x)
    (hy : Both β m u y) {B D : Finset Sweep.Site} {K J : ℝ} {P Q : Whole β →L[ℂ] Whole β}
    (hp : Edge.Fixed β B K P) (hq : Edge.Fixed β D J Q) (hK : 0 < K) (hJ : 0 < J)
    (hB : OnSide 0 true n B) (hD : OnSide 0 false m D)
    (hB' : OnSide 0 true v (B.map Flip.swap.site.toEmbedding))
    (hD' : OnSide 0 false u (D.map Flip.swap.site.toEmbedding)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, |s.re| ≤ t → |s.im| ≤ d → ‖f s‖ ≤ 1) ∧
      ∀ l : ℤ, l ≠ 0 → l.natAbs ≤ ⌊t*(N : ℝ)⌋₊ →
        ‖f ((l : ℂ)/N) -
          displacedSample (step β) ((K : ℂ)⁻¹ • P) ((J : ℂ)⁻¹ • Q) x y N l‖ ≤
          C*Real.exp (-γ*(N : ℝ)) := by
  let P₀ := (K : ℂ)⁻¹ • P
  let Q₀ := (J : ℂ)⁻¹ • Q
  let S : Table := fun i j l => displacedSample (step β) (carried β P₀ i j) Q₀ x y N l
  have haxis : (0 : Fin 2).succ ≠ 0 := Fin.succ_ne_zero _
  have hread : Reads a b p η N S :=
    horizontal β h hη hN hm hn b hx.1 hy.1
      (tested_fixed β hp hK true haxis n hB) (tested_fixed β hq hJ false haxis m hD)
  have hp' : Edge.Fixed β (B.map Flip.swap.site.toEmbedding) K (flip β P) :=
    Symmetry.fixed_digit Flip.swap β hp
  have hq' : Edge.Fixed β (D.map Flip.swap.site.toEmbedding) J (flip β Q) :=
    Symmetry.fixed_digit Flip.swap β hq
  obtain ⟨G, hG, he⟩ := horizontal β h hη hN hu hv a hx.2 hy.2
    (tested_fixed β hp' hK true haxis v hB') (tested_fixed β hq' hJ false haxis u hD')
  have hread' : Reads b a p η N (Function.swap S) := by
    refine ⟨G, hG, fun i j l hl hlN => ?_⟩
    have he' := he i j l hl hlN
    rw [← flip_smul β _ P, ← flip_smul β _ Q, sample_flip β _ _ x y N j i l] at he'
    exact he'
  obtain ⟨f, hf, hb, herr⟩ := hrec S hread hread'
  refine ⟨f, hf, hb, fun l hl hlN => ?_⟩
  simpa only [S, carried_zero] using herr l hl hlN

variable (χ : ℕ → Band) {t : ℕ → ℝ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {X Y : operators Light.Wave.Layer}
variable {i : ℕ} {m n u v : ℤ} {C E K J p η a b d h γ M : ℝ}
    {ξ ζ : sections (family χ)}

include hW in
theorem reading (hfull : Full (χ i) p η) (hη : 0 < η)
    (hm : m ≤ n) (hn : 2*a*R₀ t i ≤ ((n-m).toNat:ℝ))
    (hu : u ≤ v) (hv : 2*b*R₀ t i ≤ ((v-u).toNat:ℝ))
    (hrec : RecoveryOn a b d p η h γ M (ticks t i))
    (hC : 0 < C) (hE : 0 < E) (hK : 0 < K) (hJ : 0 < J)
    (hx : Both (χ i) m u ((C:ℂ)⁻¹ • ξ.val i)) (hy : Both (χ i) m u ((E:ℂ)⁻¹ • ζ.val i))
    {B D : Finset Sweep.Site} (hX : rowOn W X i B) (hY : rowOn W Y i D)
    (hx' : ∀ p, ‖X.val p‖ ≤ K) (hy' : ∀ p, ‖Y.val p‖ ≤ J)
    (hB : OnSide 0 true n B) (hD : OnSide 0 false m D)
    (hB' : OnSide 0 true v (B.map Flip.swap.site.toEmbedding))
    (hD' : OnSide 0 false u (D.map Flip.swap.site.toEmbedding)) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ z : ℂ, |z.re| ≤ h → |z.im| ≤ d → ‖f z‖ ≤ C*E*K*J) ∧
      ∀ j : ℤ, j ≠ 0 → j.natAbs ≤ ⌊h*R₀ t i⌋₊ →
        ‖f ((j:ℂ)/(R₀ t i:ℂ)) - wholeSample χ t W X Y ξ ζ 1 i j‖ ≤
          (C*E*K*J*M+1)*Real.exp (-γ*R₀ t i) := by
  rw [← ticks_eq] at hn hv ⊢
  obtain ⟨T,S,hT,hS,he⟩ := Crossing.truncate_samples (χ i) hW hX hY hx' hy' (ξ.val i) (ζ.val i)
    ⌊h*(ticks t i:ℝ)⌋₊ (ticks t i) (Real.exp_pos (-γ*(ticks t i:ℝ)))
  have hp : 0 < ticks t i := Nat.succ_pos _
  obtain ⟨f,hf,hb,hf'⟩ := normalized (χ i) hfull hη hp hm hn hu hv hrec hx hy hT hS hK hJ
    hB hD hB' hD'
  have hnorm : ‖((C*E*K*J:ℝ):ℂ)‖ = C*E*K*J := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < C*E*K*J)]
  refine ⟨fun z => ((C*E*K*J:ℝ):ℂ)*f z,hf.const_mul _,fun z hz hw => ?_,fun j hj hl => ?_⟩
  · dsimp only
    rw [norm_mul,hnorm]
    exact mul_le_of_le_one_right (by positivity) (hb z hz hw)
  have hs := Lower.Axial.scaled (step (χ i)) T S (ξ.val i) (ζ.val i)
    (ticks t i) j hC hE hK hJ
  dsimp only
  rw [Complex.ofReal_natCast,wholeSample,one_mul,add_mul,one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ (he j hl))
  rw [← hs,← mul_sub,norm_mul,hnorm,mul_assoc (C*E*K*J)]
  exact mul_le_mul_of_nonneg_left (hf' j hj hl) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner
end
