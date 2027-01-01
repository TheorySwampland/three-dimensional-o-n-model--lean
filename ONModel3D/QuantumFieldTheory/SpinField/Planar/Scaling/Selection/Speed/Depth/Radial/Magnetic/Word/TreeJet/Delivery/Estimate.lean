module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Axis.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose a common depth and exponent for the physical inverse, calibrated sensor and two transfer tolerances. Only the minimum usable depth depends on the test radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

open Critical MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open Network.Eliminate (low)
open Survey (panel shell thickness)
open Meet.Mixing (mean)
open Meet.Weight (actual)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {l : Filter ℕ} {w N : ℕ → ℝ} (L : ℕ)
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {F : Network.Flow.Frame κ} {b : Network.Flow.Mark.Book κ}
    {a G B n₀ k₀ n₁ b₀ : ℕ} {ζ η η₀ α τ₁ D₁ q₁ M₁ M₂ d₁ : ℝ} {R₀ ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {Q₁ : FieldLaw 2} [FiniteDimensional ℝ (low Q₁ b.base d₁)]
    {E : OrthonormalBasis κ ℝ (low Q₁ b.base d₁)}
    {rate : Arm.Rate} (v : Setting ν b D₁ M₁ M₂ q₁ rate)
    {C₁ C₂ L₁ b₁ b₂ : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "P" => Chain.accepted ν g m z t L
local notation "K" => Lookup.channel ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L
local notation "time₀" => time (log (width L)) (log (width m))
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "V₀" => fun n i => U (Depth.move i (n+a))
local notation "U₀" => actual w N
local notation "J₀" => Meet.Weight.threshold w N
local notation "p₀" => Profile.sample (fun i => panel K ((Y) i) mark) Z

variable {C₀ D₀ c₀ c : ℝ}

set_option maxHeartbeats 4400000 in
set_option maxRecDepth 5000 in
theorem estimates (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hf : Magnet.Correct ν ψ e freq τ) (hset : Target.Setup hν η) (hη : ε ≤ η)
    (hw : Meet.PositiveScale l w) (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) (hζ : 0 < ζ)
    (hρ : 64*ρ.val ≤ α) (hh : HeightBound hν ρ D₁)
    (hq : (B:ℝ)^(-τ₁) = q₁)
    (hb : ∀ s n, Baseline Z s n) (hs : ∀ s n, Consistent Z s n)
    (he : ∀ s n S, Profile.base ∘ Profile.test Z s n (S := S) = mean (V₀ s n) S)
    (hprod : Production l U₀ K Z)
    (hex : Contact.Expenses K Y mark V₀ Z l F b J₀ U₀ α C₁)
    (hend : Contact.Endpoints K Y mark V₀ l F b J₀ U₀ M α C₂ b₁ L₁ b₂)
    (h₁ : 1 ≤ b₁) (hL : 0 ≤ L₁)
    (hc : Adjust.Cap hν K G ψ e freq τ C₀ D₀ c₀ c)
    (hr : Adjust.Geometry F b m G b₀ B R₀ ρ α)
    (hc' : ε ≤ η₀) (hap : ∀ᶠ j : ℕ in atTop, Thick.Aperture ν η₀ k₀ n₀ j)
    (hk : k₀ ≤ b₀) (hring : ∀ᶠ j : ℕ in atTop, Entry.Resolved ν j b₀ n₁ ε)
    (haxis : ∀ᶠ n in l, ∀ y : F.Tone, F.size y ≤ J₀ n →
      Axis.Core hν b E R₀ B (time₀ (n+a)) y M₁ M₂ τ₁ n₁) :
    Estimates l F b J₀ U₀ p₀ rate v.L v.G v.ε := by
  have hGα : 16 ≤ (G:ℝ)*α := by
    linarith only [hr.gap,mul_le_mul_of_nonneg_left hr.spread (Nat.cast_nonneg (α := ℝ) G)]
  have hR : R₀.val ≤ 1 := by linarith only [hr.small]
  have hA : 2 ≤ R₀.val * F.protect := by linarith only [hr.room]
  have hB : b.hi < R₀.val := hr.inner.trans_lt (div_lt_self R₀.property (by norm_num))
  obtain ⟨d₀,hd₀,K₀,hK₀,c',hc₁,hinit⟩ := Axis.initial (a := a) (M := M₁) (C₀ := M₂)
    (τ₀ := τ₁) L E u hf hset hη hr.width_eq hr.index hr.margin.positive.le hGα hw hN hl hP hζ
      hr.protect hr.large hr.ratio hR hA hB hr.short he
  obtain ⟨d₂,hd₂,hspace⟩ := space hr.margin v.l
    (by linarith only [hr.protect] : 2 ≤ F.protect) (hr.ratio.symm ▸ hr.large)
  obtain ⟨d₃,hd₃,hcal⟩ := Adjust.result L u hc hr hw hN hl hP hc' hζ hap hk hb hs he
    hprod hex hend h₁
  obtain ⟨γ,hγ,hγ'⟩ := Adjust.lower_tolerance v.height (hc.one.trans hc.height) v.tuning.narrow.1
  let K₂ := Survey.allowance b₁ L₁
  have hK₂ : 1 ≤ K₂ := le_trans (by linarith only [h₁]) (Survey.enough h₁ hL)
  let d₄ := max (max d₀ (max C₁ C₂)) (max d₂ d₃)
  have hd : 1 ≤ d₄ := hd₀.trans ((le_max_left ..).trans (le_max_left ..))
  intro k
  obtain ⟨V₀',hV₀,hcal'⟩ := hcal k
  let V := max (max 5 (2*max K₀ K₂)) V₀'
  obtain ⟨H,hH⟩ := v.price_error V k
  refine ⟨d₄,hd,c/2,half_pos hc.rate,H,?_⟩
  intro μ hμ
  let β := min μ (c/2)
  have hβ := lt_min hμ (half_pos hc.rate)
  let d₅ := 2*(c/2)
  have he₀ : d₅ ∈ Set.Ioc (0:ℝ) c := ⟨by have := hc.rate; unfold d₅; positivity,(mul_div_cancel₀ c two_ne_zero).le⟩
  have hx' : Contact.Expenses K Y mark V₀ Z l F b J₀ U₀ α (max C₁ C₂) := by
    intro i η' hη'
    obtain ⟨d',hd',hp'⟩ := hex i η' hη'
    refine ⟨d',hd',?_⟩
    filter_upwards [hp'] with s hs' t' ht' j hj
    obtain ⟨h₀,h₁'⟩ := mem_Icc.mp hj
    exact hs' t' ht' j (mem_Icc.mpr ⟨(Layer.later (F.size_nonneg t')
      (le_max_left C₁ C₂)).trans h₀,h₁'⟩)
  obtain ⟨L₀,hL₀,hcost⟩ := hx'.control (hend.later (le_max_right C₁ C₂)) h₁ hL he k
    (Contact.fraction k (β/2))
    (Contact.fraction_pos k (half_pos hβ))
  obtain ⟨J₁,hJ₁⟩ := hcal' d₅ he₀ β hβ γ hγ
  obtain ⟨J₂,hJ₂⟩ := Adjust.window hprod b₀ k hβ v.tuning.room.1 v.tuning.room.2 d₅
  obtain ⟨J₃,hJ₃⟩ := Adjust.window hprod b₀ k hβ v.tuning.narrow.1 v.tuning.narrow.2 d₅
  obtain ⟨J₄,hJ₄⟩ := eventually_atTop.mp ((v.small_at (F := F) hK₀ hK₂ hc₁ k hβ hL₀).and
    (hring.and (square_late d₅)))
  refine ⟨max (max J₁ J₂) (max J₃ J₄),?_⟩
  filter_upwards [haxis,hinit,hcost,hJ₁,hJ₂,hJ₃] with n hax hi ho hc₂ ht hu y hy j hj hmin x hx
  obtain ⟨hl',hu'⟩ := mem_Icc.mp hj
  have hsub {d : ℝ} (hd' : d ≤ d₄) :
      j ∈ Icc (Meet.Weight.start d (F.size y)) (U₀ n) :=
    mem_Icc.mpr ⟨(Layer.later (F.size_nonneg y) hd').trans hl',hu'⟩
  have hcore := hax y hy
  have h₀ := hi y hy j (hsub ((le_max_left ..).trans (le_max_left ..))) hcore x
  have h₂ := ho y hy j (hsub ((le_max_right ..).trans (le_max_left ..))) x hx
  have hsp := hspace y j (mem_Icc.mp (hsub ((le_max_left ..).trans (le_max_right ..)))).1
  obtain ⟨L',P',hw',hp⟩ := hc₂ y hy j (hsub ((le_max_right ..).trans (le_max_right ..))) (by omega)
  obtain ⟨_,_,hp'⟩ := hp x hx
  obtain ⟨hsmall,hrs,hsq⟩ := hJ₄ j (by omega)
  obtain ⟨hT,_⟩ := ht j (mem_Icc.mpr ⟨by omega,hu'⟩) (hb ..) x hx
  obtain ⟨hI,hS'⟩ := hu j (mem_Icc.mpr ⟨by omega,hu'⟩) (hb ..) x hx
  obtain ⟨sheet,hp₂⟩ := hp'.sheet (u := v) hcore hq hh hρ hγ' hw' le_rfl hrs (exp_pos _).le
    hsq hT hI hS' (hsmall hsp h₀ h₂) ((le_max_right ..).trans (le_max_left ..))
    ((le_max_left ..).trans (le_max_left ..)) hV₀ (le_max_right ..) (hH F y d₅ j)
  exact sheet.approximate hβ (min_le_left ..) (min_le_right ..) hp₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
