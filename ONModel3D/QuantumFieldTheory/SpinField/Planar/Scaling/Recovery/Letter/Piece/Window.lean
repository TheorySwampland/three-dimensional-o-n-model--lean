module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Definition

/-! Each normalized projection is one entry of a local magnetic
vector. The fixed table applies the independent height only after
that vector has been read. The resulting panel is exactly the
one in the white projection estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Letter.Window (Near)
local notation "Ω" => SpinConfiguration 2

abbrev Row (q r : ℕ) := Index q × Index r
abbrev Vector (q r : ℕ) := Row q r × Fin 2 → ℝ

def coefficient (ν : ProbabilityMeasure Ω) (L : ℕ) (s : Finset Site) :=
  (Real.sqrt s.card)⁻¹ * (Real.sqrt (boxSum ν (width L)))⁻¹

def read (ν : ProbabilityMeasure Ω) (c : Site) (L q r : ℕ) (i : Site) (σ : Ω) : Vector q r :=
  fun k => Signal.field (cell c L i k.1) (fun _ => coefficient ν L (cell c L i k.1)) k.2 σ

theorem continuous_read (ν : ProbabilityMeasure Ω) (c : Site) (L q r : ℕ) (i : Site) :
    Continuous (read ν c L q r i) :=
  continuous_pi fun _ => Signal.continuous_field _ _ _

def window (ν : ProbabilityMeasure Ω) (c : Site) (L q r : ℕ) :
    Letter.Window (Vector q r) c L where
  read := read ν c L q r
  measurable i := (continuous_read ν c L q r i).measurable
  support i := by
    intro σ τ h
    funext k
    exact Signal.field_dependsOn (cell c L i k.1) (fun _ => coefficient ν L (cell c L i k.1))
      k.2 (fun x hx => h x (subset_tile hx))

def table (q r : ℕ) (m : ℝ) (u : Vector q r) (η : Heights q) : Vector q r :=
  fun k => Real.sqrt (m * (1 + (η k.1.1 : ℝ))) * u k

theorem continuous_table (q r : ℕ) (m : ℝ) : Continuous (Function.uncurry (table q r m)) :=
  continuous_pi fun k =>
    (continuous_const.mul (continuous_const.add (continuous_subtypeVal.comp
      ((continuous_apply k.1.1).comp continuous_snd)))).sqrt.mul
        ((continuous_apply k).comp continuous_fst)

theorem panel_eq (ν : ProbabilityMeasure Ω) (c : Site) (L q r : ℕ) (v : Site)
    {m : ℝ} (hm : 0 < m) (e : Near → Heights q) :
    (window ν c L q r).panel (table q r m) v e =
      Letter.White.signal (cells c L v q r) (amplitude ν L m e) := by
  funext j σ
  have hh := (e j.1.1 j.1.2.1).property.1
  have hp : 0 ≤ m * (1 + (e j.1.1 j.1.2.1 : ℝ)) := by positivity
  simp only [Letter.Window.panel,table,Letter.Window.localRead,window,read,Signal.field,
    coefficient,Letter.White.signal,cells,amplitude,Real.sqrt_div hp,
    ← Finset.mul_sum]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece
end
