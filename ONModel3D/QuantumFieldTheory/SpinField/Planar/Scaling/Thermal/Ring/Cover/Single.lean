module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Bound

/-! Each projected wall also admits a one-cut comparison with the
other side left intact. The surviving test may involve every site
outside the near volume, or every site inside the far volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover

open MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed (IsBoundedObservable)
open Wall (vacuum nearScale farScale)

variable {B K n : ℕ} {p : Wall.Pair} {d C : ℝ} {f : SpinConfiguration 2 → ℝ}

theorem first_cut (h : Cover p B K n d C) (hf : IsBoundedObservable f)
    (hp : ∀ σ, 0 ≤ f σ) (hs : DependsOn f (p.A : Set Site)ᶜ) :
    (∫ σ, nearScale B K d * p.front σ * f σ ∂vacuum) ≤
      C * ∫ σ, density (first B K n) σ * f σ ∂vacuum := by
  have hF := (IsBoundedObservable.of_continuous p.front.continuous).smul (nearScale B K d)
  have hv := (IsBoundedObservable.of_continuous (innerDensity p B K n).continuous).smul C
  rw [← inner_read (p := p) hf.1 hs (hf.integrable _),← integral_const_mul]
  simp only [← mul_assoc]
  exact integral_mono_ae ((hF.mul hf).integrable (XY.freeState betaChi))
    ((hv.mul hf).integrable (XY.freeState betaChi))
    (h.near.mono fun σ hσ => mul_le_mul_of_nonneg_right hσ (hp σ))

theorem second_cut (h : Cover p B K n d C) (hg : Wall.Geometry p B K n)
    (hf : IsBoundedObservable f) (hp : ∀ σ, 0 ≤ f σ) (hs : DependsOn f (p.D : Set Site)) :
    (∫ σ, farScale B d * p.back σ * f σ ∂vacuum) ≤
      C * ∫ σ, density (second B n) σ * f σ ∂vacuum := by
  have hG := (back_bounded p).smul (farScale B d)
  have hu := (outer_bounded hg).smul C
  have he := outer_read hg hf.1 hs
  simp only [mul_comm (f _)] at he
  rw [← he,← integral_const_mul]
  simp only [← mul_assoc]
  exact integral_mono_ae ((hG.mul hf).integrable (XY.freeState betaChi))
    ((hu.mul hf).integrable (XY.freeState betaChi))
    (h.far.mono fun σ hσ => mul_le_mul_of_nonneg_right hσ (hp σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Cover
