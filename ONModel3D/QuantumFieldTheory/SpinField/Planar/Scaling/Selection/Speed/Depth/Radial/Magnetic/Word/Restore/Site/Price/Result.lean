module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Result

/-! Recover the original ordinary word reports with the stationary estimate supplied by the full graph size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical Filter Finset WordJet PowerSeries Reference Real
open Network.Flow.Mark (Book)
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open Meet.Weight (Room)
open Contact (Realization Words Label Request marks Endpoints)
open Magnetic.Word.Geometry (Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Survey (shell thickness)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype κ] [DecidableEq κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Book κ} {F : Network.Flow.Frame κ} {m g D B₀ : ℕ}
    {K : Channel (width m) (A × Tag.Bits)}
    {p q : ℕ → ℤ → Letters (A × Tag.Bits)} {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {l : Filter ℕ} {a P : ℕ → ℝ} {N : ℕ → ℕ} {y : ℕ → X}
    {R : ℕ → F.Tone → ℝ} {Z : ℕ → Network.Table.Map F.Tone}
    {β ε ζ C C₁ C₂ C₃ C₄ B L c B' L' c' γ M η H : ℝ}
    {ν : State} {ρ : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {f : Values F a B₀}

local notation "Y" => fun j => shell m g (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "τ" => Request F ε a B₀ D
local notation "Λ" => comap (Request.time (F := F) (ε := ε) (a := a) (B := B₀) (D := D)) l
local notation "W" => row K Y mark p b y f

set_option maxHeartbeats 1600000 in
theorem priced_reports (hm : F.period = (width m:ℝ)) (hK : Meet.Mixing.Interior K)
    (hτ : b.unit.val ≤ 1) (hε : 0 < ε) (hg : 0 < g) (hεg : 16 ≤ (g:ℝ)*ε)
    (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s) (hr : Room l a P N)
    (hu : ∀ s i S, base ∘ Profile.test (S := S) U s i = mean (q s i) S)
    (ht : Trace.Trial l a K p U y)
    (hν : Growth ν η H) (hM : 0 ≤ M) (hs : Contact.Sources ν K g mark ρ q l F b P N ε C₁ M)
    (he : Contact.Expenses K Y mark q U l F b P N ε C₂)
    (hQ : Endpoints K Y mark q l F b P N R ε C₃ B L c)
    (hB : 1 ≤ B) (hL : 0 ≤ L) (hc : 0 < c)
    (hP : PricedEndpoint K Y mark p l F b a N Z β ε C₄ B' L' c')
    (hB' : 1 ≤ B') (hL' : 0 ≤ L') (hc' : 0 < c') :
    Contact.WordReports l y a F b β ε (Profile.sample (fun j => Survey.panel K (Y j) mark) U) Z := by
  obtain ⟨C,γ,hγ,ho⟩ := observed hm hK hτ hε hg hεg hν hM hs
  have hb := hB.trans (le_max_left B B')
  have hl := hL.trans (le_max_left L L')
  have hh : 1 ≤ 2*max B B'*(1+max L L') :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hb)
      (le_add_of_nonneg_right hl)
  intro k
  obtain ⟨A,hA,hts⟩ := length l a hε F k
  refine ⟨8*max B B',A*log (2*max B B'*(1+max L L')),min c c',
    one_le_mul_of_one_le_of_one_le (by norm_num) hb,mul_nonneg hA (log_nonneg hh),lt_min hc hc',?_⟩
  filter_upwards [eventually_ge_atTop 1,inside_all ha hr C F k,inside_all ha hr C₂ F k,
    inside_all ha hr C₃ F k,inside_all ha hr C₄ F k] with D hD hi hi₂ hi₃ hi₄
  obtain ⟨f,hf⟩ := priced_active hQ hB hL hP hB' hL' hi₃ hi₄
  exact ⟨slots K Y mark p b y U D (max B B') f,hf.values hb,
    priced_complete ha hy hu ht hγ ho hi he hi₂ hD hb hl (hts D) hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
