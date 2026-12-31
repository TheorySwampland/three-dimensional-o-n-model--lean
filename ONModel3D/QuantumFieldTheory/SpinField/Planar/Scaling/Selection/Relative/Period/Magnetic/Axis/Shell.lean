module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Range

/-! Scaling and scalar annular integrals of the magnetic leg. -/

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

local notation "I₀" => (Fin r ⊕ Fin 2)

section
open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace

open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (pairAt Channels)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label separated neutral insertionScale insertionCorrection outputKernel Grid.snap pairSite)
open Pair (multiplySeries)

local notation "β" => ((width m:ℝ)^(3:ℝ))

variable {a M} {T e : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {P : Label s} {t : MvPowerSeries (Fin r) ℝ}

private theorem row_pair (H : Test →ₗ[R] R) {x y X : Test} {g : Fin r → R}
    {Y : Fin r → Test} (hx : Short.Scaled a M (a.eval M t) x X)
    (hy : Product.Agrees a M y (∑ i, g i • Y i)) (u : Site) :
    a.eval M (H (blend x (linear (S u) y))) =
      ∑ j, a.eval M t * (a.eval M (g j)*a.eval M (H (blend X (linear (S u) (Y j))))) := by
  have h₁ := hx (H.comp (multiplySeries (linear (S u) y)))
  have h₂ := hy.scalar (H.comp ((multiplySeries X).comp (linear (S u))))
  have h₃ (x : Test) : H (blend x (linear (S u) y)) = H (multiplySeries (linear (S u) y) x) :=
    congrArg H (LocalTest.blend_comm _ _)
  rw [h₃,← mul_sum]
  refine h₁.trans (congrArg (_ * ·) ?_)
  change a.eval M (H (multiplySeries (linear (S u) y) X)) = _
  rw [← h₃]
  refine h₂.trans ?_
  rw [map_sum,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,map_mul]; rfl

variable (ha : Short.Advances a M (a.eval M t) P) (ht : constantCoeff t ≠ 0)
include ha ht

theorem output_scale (h : Available s) (V : Spectrum s T) (i : Band.EnergyIndex v T e) (k : Fin r)
    {x : Vector} (hx : x ≠ 0) :
    outputKernel a M V i ![P,Smooth.neutral p w k] (pairAt (b⁻¹ • x)) =
      ∑ j, rowTransfer (a := a) (M := M) V e 1 i j*∑ q', a.eval M t⁻¹*
        (a.eval M (insertionScale w 1 q' k)*
          outputKernel a M V j ![P,Smooth.neutral p w q'] (pairAt x)) := by
  have hb₀ : b ≠ 0 := (zero_lt_one.trans (Smooth.base_one v)).ne'
  obtain ⟨V₃⟩ := h.2 3 le_rfl
  have hi : Inner v := V₃.inside.low V₃.cutoff
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,sub_eq_zero]
  have hl := (Smooth.output_tendsto a M V h i ![P,Smooth.neutral p w k] L
    (pair_region (smul_ne_zero (inv_ne_zero hb₀) hx))).comp (tendsto_add_atTop_nat 1)
  refine tendsto_nhds_unique hl ?_
  have hr := tendsto_finsetSum (univ : Finset (Band.EnergyIndex v T e)) fun j _ =>
    tendsto_finsetSum (univ : Finset (Fin r)) fun q' _ =>
      Smooth.output_tendsto a M V h j ![P,Smooth.neutral p w q']
        (L.comp (LinearMap.mulLeft ℝ (rowTransfer (a := a) (M := M) V e 1 i j*
          (a.eval M t⁻¹*a.eval M (insertionScale w 1 q' k))))) (pair_region hx)
  have hlim : L (∑ j, rowTransfer (a := a) (M := M) V e 1 i j*∑ q', a.eval M t⁻¹*
      (a.eval M (insertionScale w 1 q' k)*
        outputKernel a M V j ![P,Smooth.neutral p w q'] (pairAt x))) =
      ∑ j, ∑ q', (L.comp (LinearMap.mulLeft ℝ (rowTransfer (a := a) (M := M) V e 1 i j*
          (a.eval M t⁻¹*a.eval M (insertionScale w 1 q' k)))))
            (outputKernel a M V j ![P,Smooth.neutral p w q'] (pairAt x)) := by
    simp only [map_sum,mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun q' _ => congrArg L ?_
    change _ = rowTransfer V e 1 i j*(_*_)*_
    ring
  rw [hlim]
  refine hr.congr fun N => ?_
  have hsnap : Grid.snap (width m) (N+1) (pairAt (b⁻¹ • x)) = pairSite (Grid.snap (width m) N x) := by
    rw [snap_pair]
    congr 1
    funext k
    change ⌊b^(N+1)*(b⁻¹*x k)⌋ = ⌊b^N*x k⌋
    rw [pow_succ]
    congr 1
    field_simp
  let y := Grid.snap (width m) N x
  have hout (N' : ℕ) (j : Band.EnergyIndex v T e) (q' : Fin r) :
      Smooth.output a M V j ![P,Smooth.neutral p w q'] N' (pairSite y) =
        a.eval M (rowAt V j N' (blend (P.input N') (linear (S y) ((Smooth.neutral p w q').input N')))) :=
    (leg_group a M V j N' (Smooth.batch ![P,Smooth.neutral p w q'] N') y).symm
  change _ = L (Smooth.output a M V i ![P,Smooth.neutral p w k] (N+1) _)
  rw [hsnap,hout,rowAt_shift V i N 1,map_sum]
  refine sum_congr rfl fun j _ => ?_
  have h₀ := input_shift ha ht N 1
  rw [pow_one] at h₀
  rw [row_pair (rowAt V j N) h₀ (neutral_shift p hi N 1 k)]
  rw [mul_sum,map_sum]
  refine sum_congr rfl fun q' _ => congrArg L ?_
  rw [snap_pair,hout]
  change rowTransfer V e 1 i j*(_*_)*_ = rowTransfer V e 1 i j*(_*(_*_))
  ring

variable {w} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

set_option maxHeartbeats 600000 in
theorem leg_scale (hu : Moves a M w ψ u) (h : Available s) (V : Spectrum s T)
    (i : Band.EnergyIndex v T e) {x : Vector} (hx : x ≠ 0) :
    let Φ := Pair.jetRead a M (lower a M ψ)
    legJet p w ψ u V i P (b⁻¹ • x) = (β*b^(-e)) • ∑ j, Φ (a.eval M t⁻¹) *
      legJet p w ψ u V j P x * Φ (a.eval M ((V.layer e).unipotent i j)) := by
  intro Φ
  have hr (j : Band.EnergyIndex v T e) : Φ (rowTransfer (a := a) (M := M) V e 1 i j) =
      b^(-e) • Φ (a.eval M ((V.layer e).unipotent i j)) := by
    rw [rowTransfer,pow_one,pow_one,map_smul]
    rfl
  have hs (q l : Fin r) : Φ (a.eval M (insertionScale w 1 q l)) =
      β • Φ (a.eval M (insertionCorrection w q l)) := by
    rw [insertionScale,pow_one,pow_one,map_mul,show a.eval M (C β) = algebraMap ℝ _ β from
      (a.eval M).commutes _,← Algebra.smul_def,map_smul]
  have hv (q' : Fin r) : ∑ k, u k*Φ (a.eval M (insertionScale w 1 q' k)) = β • u q' := by
    simp only [hs,mul_smul_comm,← smul_sum]
    congr 1
    rw [← velocity_correction hu q']
    exact sum_congr rfl fun k _ => mul_comm _ _

  change ∑ k, u k*Φ (outputKernel a M V i ![P,Smooth.neutral p w k] (pairAt (b⁻¹ • x))) = _
  simp only [output_scale p w ha ht h V i _ hx,map_sum,map_mul,mul_sum,hr]
  rw [sum_comm,smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  let D := Φ (a.eval M ((V.layer e).unipotent i j))
  let F (q' : Fin r) := Φ (outputKernel a M V j ![P,Smooth.neutral p w q'] (pairAt x))
  have h₁ (q' : Fin r) : ∑ k, u k*(b^(-e) • D *
      (Φ (a.eval M t⁻¹)*(Φ (a.eval M (insertionScale w 1 q' k))*F q'))) =
      (β*b^(-e)) • (Φ (a.eval M t⁻¹)*(u q'*F q')*D) := by
    have h₂ (k : Fin r) : u k*(b^(-e) • D *
        (Φ (a.eval M t⁻¹)*(Φ (a.eval M (insertionScale w 1 q' k))*F q'))) =
        (u k*Φ (a.eval M (insertionScale w 1 q' k)))*((b^(-e) • D)*(Φ (a.eval M t⁻¹)*F q')) := by ring
    simp only [h₂]
    rw [← sum_mul,hv]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul]
    congr 1 <;> ring
  refine (sum_congr rfl fun q' _ => h₁ q').trans ?_
  rw [← smul_sum]
  congr 1
  change _ = _*(∑ q', _)*_
  rw [mul_sum,sum_mul]
  rfl

end

open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace

open Recovery.Letter.Restart.Symmetry (Group3)
open UniqueCFT.Rigidity.Profile (Vector Cutoff site radialCut)
open UniqueCFT.Rigidity.Ward (annulus)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label neutral)

open UniqueCFT.Rigidity.Ward (logRadius)
open Short.Spin (Prepared Seed label)

variable {a M} {T : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n} {α : ℝ}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {V : Spectrum s 3} {f : Seed v} {t : MvPowerSeries (Fin r) ℝ}
    {χ : Vector → ℝ} {ρ : ℝ} {γ : Jet ℂ n}
    (hu : Moves a M w ψ u) (hp : Prepared a V f t α)
    (hχ : Cutoff χ ρ) (hγ : Slope V f w ψ u χ γ)

local notation "Φ" => Pair.jetRead a M (lower a M ψ)
include hp hu hχ hγ

theorem shifted_slope (L : Spectrum s T) (j : Band.EnergyIndex v T Δ) (i : Fin 2) (d : ℕ) :
    Settles (fun k => nearJet a M (lower a M ψ) w u χ k (rowAt L j (k+d)) ((label V f i).input (k+d)))
      (motion ψ t γ d * Φ (L.entry a M j ((label V f i).input 0))) := by
  have ht : constantCoeff t ≠ 0 := by
    rw [hp.base]
    exact (Real.rpow_pos_of_pos (zero_lt_one.trans (Smooth.base_one v)) _).ne'
  have ha := Short.Spin.advances a M V f hp.available (hp.lower.trans hp.upper)
    (a.eval M t) i (hp.step M i)
  have h := settles_shift hu ha ht L hχ (fun k : Band.EnergyIndex v T Δ => hγ L k i) d j
  rw [transport ha ht] at h
  exact h

theorem shell_pair {χ' : Vector → ℝ} {ρ' : ℝ} {γ' : Jet ℂ n} (hχ' : Cutoff χ' ρ')
    (hγ' : Slope V f w ψ u χ' γ') (L : Spectrum s T) (j : Band.EnergyIndex v T Δ) (i : Fin 2) (d : ℕ) :
    (∫ x, (χ' (b^d • x)-χ x) • legJet p w ψ u L j (label V f i) x) =
      (motion ψ t γ' d-γ)*Φ (L.entry a M j ((label V f i).input 0)) := by
  have h₁ := shifted_slope hu hp hχ' hγ' L j i d
  have h₂ := (hγ L j i).shift d
  refine (shell_value p hu hp.available hχ' hχ L j (label V f i) d).unique ?_
  intro ℓ
  rw [sub_mul,map_sub]
  exact ((h₁ ℓ).sub (h₂ ℓ)).congr fun k => (map_sub ℓ _ _).symm

theorem shell_power (L : Spectrum s T) (j : Band.EnergyIndex v T Δ) (i : Fin 2) (d : ℕ) :
    annulus χ (legJet p w ψ u L j (label V f i)) (logRadius b⁻¹ d) =
      (motion ψ t γ d-γ)*Φ (L.entry a M j ((label V f i).input 0)) := by
  rw [annulus_power]
  exact shell_pair p hu hp hχ hγ hχ hγ L j i d

theorem shell_scalar {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (hf : g ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ g) (s₀ : ℝ) :
    ∃ d : Jet ℂ n, ∀ {T : ℝ} (L : Spectrum s T) (j : Band.EnergyIndex v T Δ) (i : Fin 2),
      annulus χ (legJet p w ψ u L j (label V f i)) s₀ =
        d*Φ (L.entry a M j ((label V f i).input 0)) := by
  have hb := Smooth.base_one v
  let c := Real.exp (-s₀)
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

  obtain ⟨γ',hγ'⟩ := near_slope V f hu hp.available (hp.lower.trans hp.upper) hp.full hν hS hf hQ hχ'
  refine ⟨motion ψ t γ' d-γ,fun L j i => ?_⟩
  refine Eq.trans ?_ (shell_pair p hu hp hχ hγ hχ' hγ' L j i d)
  refine MeasureTheory.integral_congr_ae (.of_forall fun x => ?_)
  have h₃ : l • b^d • x = c • x := by rw [smul_smul,div_mul_cancel₀ _ hbd.ne']
  change (χ (c • x)-χ x) • _ = (χ (l • b^d • x)-χ x) • _
  rw [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis
end
