module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Shifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Panel

/-! Read the bounded forecast in the common finite cylinder and translate the whole experiment to the actual magnetic site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor)
open Recovery.Layer.Band (domain)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {I : Type} {Y : I → Observable}
    {G : Observable} {C D : ℝ}

open Block (width center region)
open Survey (span thickness district hub blocks)
open StatisticalMechanics (move)
open Layout (Room central diameter bias)
open Recovery.Layer.Band.Tree (combine)
variable {m j g H L N : ℕ} {a : Signal.Mark} {ρ : Spacing} {y : Site}
local notation "H₀" => thickness 4 j
local notation "Z" => center 0 L (Prod.fst a)
local notation "B" => span m g H₀ a L

open Reference
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (iterate)
open Meet.Terminal (rule)
open Selection.Return.Local.Digit.Hole (ancestor)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {S : Finset Site}
    (P : Sensor A 0 L) (hK : Meet.Mixing.Interior K) (hr : Repeated L P.read)
local notation "thin" => Survey.shell m g H₀ a
local notation "thick" => Layout.sensor m N ρ j a
local notation "small" => Survey.stop m g H₀ (Prod.fst (Prod.snd a))
local notation "point" => ancestor m (small+1) (Prod.fst a)
local notation "Y₀" => Recovery.Layer.Band.Tree.output (iterate (rule hK) P small)
local notation "scale" => Layout.depth m (j^N) (diameter ρ a)
local notation "W₀" => Recovery.Layer.Band.Tree.output (iterate (rule hK) P scale)


open Real Filter
open Transfer (placed)

def Twin (ν : ProbabilityMeasure Ω) (δ : ℝ) (k n₀ j : ℕ) :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {L H : ℕ} (P : Sensor A 0 L) (u o : Site) {r : ℕ},
    j^k ≤ H → P.Small H (domain H) δ → n₀ ≤ r → 0 < r →
    region o L (box H) ⊆ box (r-1) →
    ∀ {G : Observable} {C : ℝ}, Test G C → 0 < C →
    DependsOn G (region o L (box (H/2)) : Set Site) →
    let W := placed (Survey.position u H) P o
    let g := forecast ν W G
    (∀ i, |g i| ≤ C) ∧ wallReading ν (value W g - G) r ≤ C * exp (-((j:ℝ)^2)) ∧
      wallReading (freeCube r) (value W g - G) r ≤ C * exp (-((j:ℝ)^2))

theorem twin (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ k n₀ : ℕ, 0 < k ∧ ∀ᶠ j : ℕ in atTop, Twin ν δ k n₀ j :=
  physical hν

variable {δ : ℝ} {k n₀ r : ℕ}
local notation "H₁" => Layout.reach m (j^N) (diameter ρ a)

include hr in
theorem reading (hν : IsFreeBoundaryState betaChi ν)
    (h : Layout.Placed m N j (diameter ρ a) a.1)
    (hg : 32 ≤ g * ρ.val) (ha : width m * (g * H₀) ≤ a.2.1)
    (hs : DependsOn G (StatisticalMechanics.move Z (box B) : Set Site))
    (hb : Test G C) (hc : 0 < C) (hy : Layout.Aligned L (diameter ρ a) r a.1 y)
    (hn : n₀ ≤ r) (hk : k ≤ N)
    (ht : Twin ν δ k n₀ j) (hp : (W₀).Small H₁ (domain H₁) δ)
    (t : Entry.support K thick ⊆ S) :
    let W := Entry.sample K thick t
    let v := forecast ν (W.obs P) G
    let F := W.value P v ∘ StatisticalMechanics.shift (-y) - G ∘ StatisticalMechanics.shift (-y)
    (∀ i, |v i| ≤ C) ∧ wallReading ν F r ≤ C * exp (-((j:ℝ)^2)) ∧
      wallReading (freeCube r) F r ≤ C * exp (-((j:ℝ)^2)) := by
  let u := Layout.origin m (j^N) (diameter ρ a) a.1
  let o := bias m (j^N) (diameter ρ a) L a.1 y
  have he : j^k ≤ H₁ := (Nat.pow_le_pow_right h.positive (by omega : k ≤ 4*N)).trans
    (h.gap.trans (Nat.sub_le ..))
  have hv := ht W₀ u o he hp hn (Entry.radius_pos y h.room hy)
    (h.room.support hy) (hb.comp (continuous_shift _).measurable) hc
    (thick_center h.room hg ha hs y)
  let W := Entry.sample K thick t
  have hw : placed (Survey.position u H₁) W₀ o =
      fun i => W.obs P i ∘ StatisticalMechanics.shift (-y) :=
    funext fun i => (Entry.report_placed P hK hr t y i).symm
  dsimp only at hv
  erw [hw,forecast_shift hν (-y) (W.obs_measurable P) hb.1] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
