module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Channel.Even
public import UniqueCFT.Analysis.Rigidity.Ward.BoundaryControl
public import UniqueCFT.Analysis.Rigidity.Ward.ShellTrace

/-! Near every label the insertion has the contact term of the neutral flux. -/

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

open UniqueCFT.Rigidity.Arc (RealJet)

attribute [local instance] jetGroup jetSpace jetComplete

open UniqueCFT.Rigidity.Profile (Vector Cutoff separation)
open UniqueCFT.Rigidity.Ward (Flux Contact RadialTest annulus)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label Region separated neutral)

variable {a M} {q n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n}

theorem legMap_row (V : Spectrum s 3) (y : Vector) (c : Fin r → Jet ℂ n) :
    legMap p w u ψ V y c = levelRow p w ψ u V 3 y c := by
  funext j
  change ∑ i, legJet p w ψ u V j (neutral p w i) y*c i = ∑ i, c i*_
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem leg_contact (hu : Moves a M w ψ u) (h : Available s) {ν : Collision.State}
    {S₀ : LatticeFamily} {f : RealTest} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ f) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    (hr : RadialTest χ) (hs : Round v χ) {γ : Fin r → Fin r → Jet ℂ n} (hγ : Slope p w ψ u χ γ)
    (V : Spectrum s 3) (hF : Flux (rate a M w (lower a M ψ)) (legFlux p w u ψ V h χ)
      (fluxRate p w ψ u V h χ)) {K : Set (Region (q+1))} (hK : IsCompact K) (hd : K ⊆ separated (q+1))
    (c : Fin (q+1) → Fin r → Jet ℂ n) (i : Fin (q+1)) :
    Contact K χ b⁻¹ (rate a M w (lower a M ψ)) (fluxRate p w ψ u V h χ) (legFlux p w u ψ V h χ)
      (arcKernel a M p w (lower a M ψ) (q+1)) (moreKernel a M p w (lower a M ψ) (q+1)) u c i := by
  obtain ⟨T₀,h₀⟩ := local_expansion p w ψ u h c i hK hd
  obtain ⟨V'⟩ := h.2 (max 3 T₀) (le_max_left _ _)
  have hT : (3:ℝ) ≤ max 3 T₀ := le_max_left _ _
  have hb := Smooth.base_one v
  have hb₀ := zero_lt_one.trans hb
  refine (h₀ _ (le_max_right _ _) V').contact (levelChannels p hu h V') hK hχ hr
    (fun x _ => arc_slots a M p w (lower a M ψ) x) hF (fun x hx => ?_) ?_
  · refine UniqueCFT.Rigidity.Ward.traces_projected (I := neutralRows p w ψ V)
      (L := slotRows p w (lower a M ψ) V 3 x c i) hχ (legMap_continuous p w u ψ V h)
        (fun t => leg_neutral V hu h hν hS hf hQ hχ hs hγ (c i) t)
          (fun y => slotRows_neutral p w (lower a M ψ) h V le_rfl (hd hx) c i y) fun y hy => ?_
    rw [legMap_row]
    exact (critical_change h V V' hT (hd hx) c i hy (c i)).symm
  · rintro ⟨e,he'⟩ hq x _ y
    have h₁ : b⁻¹*((b⁻¹)^3*((b^(3:ℝ)*b^(3:ℝ))*b^(-e))) = 1 := hq
    have h₂ : b⁻¹*((b⁻¹)^3*((b^(3:ℝ)*b^(3:ℝ))*b^(-e))) = b^(2-e) := by
      rw [show (b⁻¹)^3 = b^(-(3:ℝ)) by rw [Real.rpow_neg hb₀.le,inv_pow]; norm_cast,
        ← Real.rpow_neg_one b,← Real.rpow_add hb₀,← Real.rpow_add hb₀,← Real.rpow_add hb₀,
        ← Real.rpow_add hb₀]
      congr 1
      ring
    rw [h₂] at h₁
    have h₃ : (2:ℝ)-e = 0 := (Real.rpow_right_inj hb₀ hb.ne').mp (h₁.trans (Real.rpow_zero _).symm)
    obtain rfl : e = 2 := by linarith
    by_cases hy : y = 0
    · rw [hy,neg_zero]
    refine congrArg (levelRead p w ψ V' c i ⟨2,he'⟩ x) ?_
    funext l j
    exact even_row h hν hS hf hQ V' ((by norm_num : (2:ℝ) ≤ 3).trans hT) j l hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
