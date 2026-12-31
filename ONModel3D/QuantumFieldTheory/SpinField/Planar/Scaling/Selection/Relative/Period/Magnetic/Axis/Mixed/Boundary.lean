module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Contact

/-! Contact of a neutral insertion at any leg of a mixed correlation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed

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




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff)
open UniqueCFT.Rigidity.Ward (annulus annulus_map part Traces Flux Contact RadialTest slot)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {χ : Vector → ℝ} {ρ α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}
    {t : MvPowerSeries (Fin r) ℝ} {γ : Fin r → Fin r → Jet ℂ n}
    {J : ℝ → Jet ℂ n} {S₁ : (Fin 2 → Jet ℂ n) →L[ℝ] Fin 2 → Jet ℂ n}

set_option maxHeartbeats 1800000 in
theorem leg_contact (hu : Moves a M w ψ u) (hp : Prepared a V f t α) (hΔ : Δ < 1)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hf : g ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ g) (hχ : Cutoff χ ρ) (hr : RadialTest χ)
    (hs : Round v χ) (hγ : Response.Slope p w ψ u χ γ)
    (hE : Flux (rate a M w (lower a M ψ)) (legFlux p w u ψ V hp.available χ)
      (fluxRate p w ψ u V hp.available χ))
    (hJ : ShellValue p V f w ψ u χ J)
    (hM : Flux (spinRate (lower a M ψ) t) (fun s => scalarAction (J s)) S₁)
    {K : Set (Region (q+1))} (hK : IsCompact K) (hd : K ⊆ separated (q+1))
    (c : Fin (q+1) → (Fin r ⊕ Fin 2) → Jet ℂ n) (i : Fin (q+1)) :
    let W := labels p w (label V f)
    Contact K χ b⁻¹ (generator w t (lower a M ψ)) (both (fluxRate p w ψ u V hp.available χ) S₁)
      (fun s => both (legFlux p w u ψ V hp.available χ s) (scalarAction (J s)))
      (mixed a M W (lower a M ψ) (q+1)) (incoming a M W (lower a M ψ) (q+1)) (pad r n u) c i := by
  intro W
  have h := hp.available
  have hF := flux hE hM
  have hb := Smooth.base_one v
  have hb₀ := zero_lt_one.trans hb
  refine contact_add hχ hr ⟨inv_pos.mpr hb₀,inv_lt_one_of_one_lt₀ hb⟩
    (fun x _ => slots a M W (lower a M ψ) x)
    (fun x => restrict_slots _ (extra_slots a M W (lower a M ψ) x)) (split (c i)).symm ?_ ?_
  · let y := left r n (c i)
    let C := Function.update c i (pad r n y)
    have hy : C i = pad r n y := Function.update_self ..
    obtain ⟨T₀,h₀⟩ := neutral_series p w ψ u V f h C i y hy hK hd
    obtain ⟨L⟩ := h.2 (max 3 T₀) (le_max_left _ _)
    have hT : (3:ℝ) ≤ max 3 T₀ := le_max_left _ _
    have hex := h₀ _ (le_max_right _ _) L
    refine regular_contact hex (hex.contact (levelChannels p hu h L) hK hχ hr
      (fun x _ => slots a M W (lower a M ψ) x) hF (fun x hx s => ?_) ?_)
    · obtain ⟨G,hG⟩ := leg_range p hu h hν hS hf hQ hχ hs hγ s
      have hj : legFlux p w u ψ V h χ s y = columnMatrix G y := by
        have h₁ := UniqueCFT.Rigidity.Ward.annulus_project (neutralPart p w ψ V h) hχ
          (legMap_continuous p w u ψ V h) s y
        rw [leg_annulus V h hχ y _ fun j i => hG V j i,neutralPart_rows] at h₁
        exact h₁
      have h₁ := annulus_map hχ (neutral_continuous (ψ := ψ) (w := w) (u := u) p h L)
        (readBand ψ W L C i 3 y (three v _) x) s
      refine h₁.symm.trans ((neutral_annulus p V f h hχ L hT (hd hx) C i y s (G := G)
        (fun j l => hG L j l)).trans ?_)
      rw [slot,hy,both_pad,hj]
    · rintro ⟨e,he'⟩ hq x _ Z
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
      by_cases hz : Z = 0
      · rw [hz,neg_zero]
      refine congrArg (readBand ψ W L C i 3 y ⟨2,he'⟩ x) ?_
      funext l j
      exact even_row h hν hS hf hQ L ((by norm_num : (2:ℝ) ≤ 3).trans hT) j l hz

  · let y := right r n (c i)
    let C := Function.update c i (spin r n y)
    have hy : C i = spin r n y := Function.update_self ..
    obtain ⟨T₀,h₀⟩ := spin_series p w ψ u V f h C i y hy hK hd
    obtain ⟨L⟩ := h.2 (max 3 T₀) (le_max_left _ _)
    have hT : Δ ≤ max 3 T₀ := (hp.lower.trans hp.upper).trans (le_max_left _ _)
    have hex := h₀ _ (le_max_right _ _) L
    refine regular_contact hex (hex.contact (channels p hu hp L) hK hχ hr
      (fun x _ => slots a M W (lower a M ψ) x) hF (fun x hx s => ?_) ?_)
    · have h₁ := annulus_map hχ (spin_continuous (ψ := ψ) (w := w) (u := u) p V f h L)
        (readBand ψ W L C i Δ y (Axis.resonance v _) x) s
      refine h₁.symm.trans ((spin_annulus p V f h hχ hJ L hT (hd hx) C i y s).trans ?_)
      rw [slot,hy,both_spin]
    rintro ⟨e,he'⟩ hq x _ z
    have h₁ : b⁻¹*((b⁻¹)^3*((b^(3:ℝ)*b^Δ)*b^(-e))) = 1 := hq
    have h₂ : b⁻¹*((b⁻¹)^3*((b^(3:ℝ)*b^Δ)*b^(-e))) = b^(Δ-1-e) := by
      rw [show (b⁻¹)^3 = b^(-(3:ℝ)) by rw [Real.rpow_neg hb₀.le,inv_pow]; norm_cast,
        ← Real.rpow_neg_one b,← Real.rpow_add hb₀,← Real.rpow_add hb₀,← Real.rpow_add hb₀,
        ← Real.rpow_add hb₀]
      congr 1
      ring
    rw [h₂] at h₁
    have h₃ : Δ-1-e = 0 := (Real.rpow_right_inj hb₀ hb.ne').mp (h₁.trans (Real.rpow_zero _).symm)
    rcases mem_insert.mp he' with he|he
    · linarith
    linarith [(Band.level_range he).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Axis.Mixed
end
