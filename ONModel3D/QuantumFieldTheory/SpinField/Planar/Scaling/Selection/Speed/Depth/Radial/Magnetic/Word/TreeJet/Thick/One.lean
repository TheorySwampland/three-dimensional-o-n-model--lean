module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Tariff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Thin

/-! Combine both angular comparisons with the actual measured first moment of a thin marker at the same leaf. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Reference Recovery.Letter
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

open Meet.Mixing (mean)
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Layer.Band.Tree (iterate)
open Recovery.Letter.Restart (Repeated)
open Meet.Terminal (rule)
open Real Reference
open Survey (Index)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) (A × Tag.Bits)} {P : Sensor (A × Tag.Bits) 0 L}
    {hν : IsFreeBoundaryState betaChi ν} {w : List Signal.Mark}
    {δ c : ℝ} {q : Spacing} {k n₀ r : ℕ} {S : Finset Site}
local notation "thin" => Survey.shell m g H₀
local notation "thick" => Layout.sensor m N ρ j
local notation "R₀" => Survey.referenceMass (K := K) (g := g) (H := H₀) Tag.mark w (Reference.Sensor.draw (reader P) ν)


variable (hK : Meet.Mixing.Interior K) (hr : Repeated L P.read)
    (Q : Model (↥S → A × Tag.Bits))
    (hQ : ∀ x, Q.base x = entries ((reader P).draw ν) S x)

def Weak (hK : Meet.Mixing.Interior K) (P : Sensor (A × Tag.Bits) 0 L) (j : ℕ) (δ : ℝ) :=
  ∀ l, l+1 ≤ j → ∀ H ≥ 4, (iterate (rule hK) P l).output.Small H (domain H) δ

include hr hQ in
theorem one (hap : Aperture ν δ k n₀ j) (hweak : Weak hK P j δ)
    (hp : Contact.Parcel m g 0 j K w) (ht : Price hν K P g j w D c)
    (hk : k ≤ N) (hg : 128 ≤ g * ρ.val)
    (i : Index w) (h : Layout.Placed m N j (diameter ρ (w.get i)) (w.get i).1)
    (ha : (w.get i).2.1 ≤ width m * width m^j)
    (hq : |q.val⁻¹ / width L - ((w.get i).2.1:ℝ)| ≤ 1)
    (hy : Layout.Aligned L (diameter ρ (w.get i)) r (w.get i).1 y)
    (hr₀ : 4 * span m g H₀ (w.get i) L ≤ r)
    (s : Entry.support K (thin (w.get i)) ⊆ S) (t : Entry.support K (thick (w.get i)) ⊆ S) :
    let a := w.get i
    let V := Entry.sample K (thin a) s
    let W := Entry.sample K (thick a) t
    let G := field hν m g j L a q y
    let f := forecast ν (W.obs P) G
    let v := forecast ν (V.obs P) (marker P m g j a (R₀ i))
    let e := D * exp (-c*j)
    let F := W.value P f ∘ StatisticalMechanics.shift (-y) - origin hν q a.2.2
    Test G D ∧ (∀ z, |f z| ≤ D) ∧
      (∑ z, Q.charge W z * |Q.average W V v z - f z|) ≤ e ∧
      wallReading ν F r ≤ e ∧ wallReading (freeCube r) F r ≤ e ∧
      DependsOn G (StatisticalMechanics.move (center 0 L a.1) (box (span m g H₀ a L)) : Set Site) ∧
      4 * span m g H₀ a L ≤ r ∧
      WallGate.Door.predict r (G ∘ StatisticalMechanics.shift (-y)) =
        WallGate.Door.predict r (origin hν q a.2.2) := by
  intro a V W G f v e F
  have hg₀ : 0 < g := Nat.cast_pos.mp (pos_of_mul_pos_left
    (by linarith only [hg] : 0 < g * ρ.val) ρ.property.le)
  have hv := (hp.gaps.2.2.2 i).1
  have ho := hy.center_le
  have hu : y-center 0 L a.1 ∈ box (10*width L) := by
    rw [mem_box_norm,← dist_eq_norm,dist_comm,Nat.cast_mul,Nat.cast_ofNat]
    exact ho
  obtain ⟨E,hE,hD,het⟩ := ht
  obtain ⟨hz,hG,hs,he⟩ := het i q y hq hu
  have he' : E * exp (-((j:ℝ)^2)) ≤ e :=
    (le_add_of_nonneg_right (integral_nonneg fun _ => abs_nonneg _)).trans he
  have hl := hap.large
  have hd := Entry.thin_depth h hg₀ hv ha
  have hn : n₀ ≤ r := by
    have hu := Layout.large_span m g hap.reserve a L
    exact (Nat.le_mul_of_pos_right _ (Block.width_pos L)).trans
      (hu.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans hr₀))
  have hh : 4 ≤ Layout.reach m (j^N) (diameter ρ (w.get i)) := by
    have := h.room.size.1
    have := Layout.Room.positive (j^N)
    omega
  have h₁ := hweak _ h.stop_le _ hh
  have h₂ := hap.thin _ (hweak _ hd _ (by omega))
  have h₃ : 32 ≤ g * ρ.val := by linarith only [hg]
  obtain ⟨hf,hν',hπ⟩ := reading P hK hr hν h h₃ hv hs hG hE hy hn hk hap.thick h₁ t
  have hf₀ : Test (W.value P f ∘ StatisticalMechanics.shift (-y)) E :=
    (W.value_test P hf).comp (continuous_shift _).measurable
  have hf₁ : IsBoundedObservable (W.value P f ∘ StatisticalMechanics.shift (-y)) :=
    ⟨hf₀.1,E,hf₀.2⟩
  exact ⟨⟨hG.1,fun σ => (hG.2 σ).trans hD⟩,fun z => (hf z).trans hD,
    (finite P hK hr Q hQ s t hν h.room h₃ hv hG hE hs
      (marker_test P m g j a hz) (by positivity) h₂).trans he,
    (replace hν q hl ho hr₀ ν hf₁ hG).trans_le (hν'.trans he'),
    (replace hν q hl ho hr₀ (freeCube r) hf₁ hG).trans_le (hπ.trans he'),
    hs,hr₀,project hν q hl ho hr₀⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
