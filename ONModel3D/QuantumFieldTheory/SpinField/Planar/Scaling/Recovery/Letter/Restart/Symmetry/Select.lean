module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Tolerance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag

/-! An actual trigonometric letter table with the full spatial
and internal signed-permutation law. The stability estimate remains
the original free-box estimate at every later width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open MeasureTheory StatisticalMechanics Filter NonGaussian Critical
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root
open Quantize (Plan)
open Piece (Row Heights)
open Letter.Window (Near)
open Layer.Band (domain)
open Change (free factor)
open Metric
local notation "Ω" => SpinConfiguration 2

open UniqueCFT.Report (Law)
open Signed (Compatible)
open Layer.Match

variable {ν : ProbabilityMeasure Ω} {η K ε : ℝ}

theorem shifted_action {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (P : Plan H (volume : Measure unitInterval)) (q r : ℕ) (m : ℝ) (g : Group3) :
    (panel q r g).Compatible (shifted P q r m) (report P q r g) := by
  rintro x ⟨a,b⟩
  exact Grid.mass P (index q g.1) (panel q r g) (experiment_measurable q r m x)
    (experiment_measurable q r m _) (experiment_equivariant q r m g x) a b

variable {q r : ℕ} {A : Type} [Fintype A]

structure Adapted (f : Row q r → RealTest) (R : Tag.Vector (Row q r) → Law A)
    (ρ : Group3 →* Equiv.Perm A) : Prop where
  profile : ∀ u j x, f (row q r u j) (point u x) = f j x
  rule : ∀ g, (panel q r g).Compatible R (ρ g)

def bits (ρ : Group3 →* Equiv.Perm A) : Group3 →* Equiv.Perm (A × Tag.Bits) where
  toFun g := tagged (ρ g) g.2
  map_one' := by
    simp only [tagged,map_one,Prod.snd_one]
    rfl
  map_mul' g h := by
    simp only [tagged,map_mul,Prod.snd_mul]
    rfl

theorem Adapted.tagged {f : Row q r → RealTest} {R : Tag.Vector (Row q r) → Law A}
    {ρ : Group3 →* Equiv.Perm A} (h : Adapted f R ρ) (g : Group3) (e : Tag.Gain) (t : ℝ) :
    (Signed.pair (row q r g.1).optionCongr g.2).Compatible (Tag.channel e R t) (bits ρ g) :=
  response (h.rule g) e t

theorem select (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hη : 0 < η) (hK : 0 < K)
    (hg : ∀ s, Charge.Regular (boxSum ν) (3/2 + η) K s)
    (hA : Scaling.Equator.Window.Ramp.Shell.Average ν) (hε : 0 < ε) :
    ∃ (q r : ℕ) (A : Type) (_ : Fintype A) (_ : MeasurableSpace A)
      (_ : MeasurableSingletonClass A) (f : Row q r → RealTest)
      (R : Tag.Vector (Row q r) → Law A) (e : Tag.Gain) (d : ℝ)
      (ρ : Group3 →* Equiv.Perm A), Tag.Fits ν ε f R e d ∧ Adapted f R ρ := by
  obtain ⟨e,d,hd,he⟩ := Tag.reserve hε
  obtain ⟨q,r,m,S,P,t,f,l,s,a,hq,hr,ht',hf,hu,hs,ha,h⟩ :=
    bumped hν ht hη hK hg hA (half_pos hε)
  let U := shifted P q r m
  let R := Harmonic.rule U l s
  refine ⟨q,r,(P.power (Piece.Index q)).Alphabet (Row q r × Fin 2),inferInstance,inferInstance,inferInstance,f,R,e,d,report P q r,
    ⟨hq,hr,⟨t,ht',hf⟩,Harmonic.stable U l hs,Harmonic.continuous U l s,
      Harmonic.analytic U l s,fun _ ht => Harmonic.tagged_bounds U l e hs ht,hd,?_⟩,
    ⟨hu,fun g => Signed.harmonic (shifted_action P q r m g) l s⟩⟩
  filter_upwards [h] with L hl c n hn T Q u hT hQ
  have hp := hl c n hn _ (Sensor.Close.self _ _ ha.le)
  exact he (R 0) u hp hT hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
